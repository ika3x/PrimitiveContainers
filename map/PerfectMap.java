import java.security.SecureRandom;
import java.util.Arrays;
import java.util.HashMap;
import java.util.Iterator;
import java.util.NoSuchElementException;
import java.util.Random;
import java.util.concurrent.ThreadLocalRandom;
import java.util.function.LongToIntFunction;
import java.util.Objects;
import java.util.PrimitiveIterator;
import java.util.function.BiConsumer;
import java.util.function.BiFunction;
import java.util.function.Function;
import java.util.function.LongBinaryOperator;

class PerfectMapi64i64 {
    static final int KEY_NOT_FOUND_RESULT = 0;

    private AvlPooli64 trees;

    private long[][] keys;
    private long[][] values;
    private int size = 0, mask;
    private final LongToIntFunction hash;
    
    public PerfectMapi64i64(int expected, LongToIntFunction hashFunction) {
        int initCap = 2;
        while (initCap < (expected << 1)) initCap <<= 1;

        keys = new long[initCap][];
        trees = new AvlPooli64(8);

        mask = initCap - 1;
        values = new long[initCap][];
        hash = hashFunction;
    }

    public PerfectMapi64i64() {
        this(4, Hashi64i32.randomSeededSplitMix64());
    }

    private void putInternal(long key, long value) {
        int h = hash.applyAsInt(key) & mask;

        if (keys[h] == null) {
            keys[h] = new long[3]; 
            values[h] = new long[2];
        }
        long[] kVec = keys[h];  
        long[] vVec = values[h];  
        
        if (kVec[0] < 0) {
            kVec[1] = trees.put((int)kVec[1], key, value);
            if (trees.changed) {
                kVec[0]--;
                size++;
            }
        } else {
            int fRes = find(kVec, key);
            if (fRes != KEY_NOT_FOUND_RESULT) {
                vVec[fRes - 1] = value;
                return;
            } else if (kVec[0] + 1 == kVec.length) {
                extendVector(h);
                kVec = keys[h];
                vVec = values[h];
            }

            size++;

            if (kVec[0] < 0) {
                kVec[1] = trees.put((int)kVec[1], key, value);
                kVec[0]--;
            } else {
                kVec[(int)kVec[0] + 1] = key;
                vVec[(int)kVec[0]] = value;
                kVec[0]++;
            }
        }
    }

    private void removeInternal(long key) {
        int h = hash.applyAsInt(key) & mask;
        long[] kVec = keys[h];    
        if (kVec == null) return;

        if (kVec[0] < 0) {
            kVec[1] = trees.remove((int)kVec[1], key);
            if (trees.changed) {
                kVec[0]++;
                size--;
            }
        } else {
            long[] vVec = values[h]; 
            int fRes = find(kVec, key);
            
            if (fRes != KEY_NOT_FOUND_RESULT) {
                kVec[fRes] = kVec[(int) kVec[0]];
                vVec[fRes - 1] = vVec[(int) kVec[0] - 1];
                kVec[0]--;
                size--;
            }
        }
    }

    public void put(long key, long value) {
        int oldSize = size;

        putInternal(key, value);
        if (size != oldSize && size >= keys.length) {
            if (keys.length >= (1 << 30)) {
                throw new IllegalStateException("Maximum capacity reached.");
            }

            rehash(keys.length << 1);
        }
    }

    public void remove(long key) {
        int oldSize = size;

        removeInternal(key);

        int cap = keys.length;

        if (size != oldSize && cap >= 8 && size <= cap / 4) {
            rehash(cap >>> 1);
        }
    }

    public boolean containsKey(long key) {
        int h = hash.applyAsInt(key) & mask;
        if (keys[h] == null) return false;

        int fRes = find(keys[h], key);
        return fRes != KEY_NOT_FOUND_RESULT;
    }

    public long get(long key) {
        int h = hash.applyAsInt(key) & mask;
        int fRes;
        if (keys[h] == null || (fRes = find(keys[h], key)) == KEY_NOT_FOUND_RESULT) {
            throw new NoSuchElementException("Key " + key + " not found.");
        } else if (keys[h][0] >= 0) {
            return values[h][fRes-1];
        } else {
            return (long)trees.val[fRes];
        }
    }

    private int find(long[] kVec, long key) {
        if (kVec[0] < 0) {
            return trees.find((int)kVec[1], key);
        } else {
            int s = (int) kVec[0];
            for (int i = 1; i <= s; i++) {
                if (kVec[i] == key) return i;
            }
        }

        return KEY_NOT_FOUND_RESULT;
    }

    private void extendVector(int index) {
        if (keys[index] == null) {
            keys[index] = new long[3];
            values[index] = new long[2];
            return;
        }

        int target = switch (keys[index].length) {
            case 3 -> 5;
            case 5 -> 9;
            case 9 -> -1; // treeify flag
            default -> throw new IllegalStateException("keys[" + index + "] has length " + keys[index].length + ".");
        };

        if (target >= 0) {
            keys[index] = Arrays.copyOf(keys[index], target);
            values[index] = Arrays.copyOf(values[index], target - 1);
        } else {
            long[] kVec = keys[index];
            long[] vVec = values[index];
            
            int root = 0;
            for (int i = 1; i <= 8; i++) {
                root = trees.put(root, kVec[i], vVec[i-1]);
            }
            
            keys[index][0] = -8;
            keys[index][1] = root;
        }
    }

    private void rehash(int newCapacity) {
        if (newCapacity < 2 || (newCapacity & (newCapacity - 1)) != 0) {
            throw new IllegalArgumentException("Capacity must be a power of two and >= 2.");
        }

        PerfectMapi64i64 rebuilt = new PerfectMapi64i64(newCapacity >>> 1, hash);

        long[] dumpedKeys = null;
        long[] dumpedValues = null;

        for (int bucket = 0; bucket < keys.length; bucket++) {
            long[] kVec = keys[bucket];

            if (kVec == null) {
                continue;
            }

            int count = (int) kVec[0];

            if (count >= 0) {
                long[] vVec = values[bucket];

                for (int i = 0; i < count; i++) {
                    rebuilt.putInternal(kVec[i + 1], vVec[i]);
                }
            } else {
                count = -count;

                if (dumpedKeys == null || dumpedKeys.length < count) {
                    dumpedKeys = new long[count];
                    dumpedValues = new long[count];
                }

                int dumped = trees.dump((int) kVec[1], dumpedKeys, dumpedValues, 0);

                for (int i = 0; i < dumped; i++) {
                    rebuilt.putInternal(dumpedKeys[i], dumpedValues[i]);
                }
            }
        }

        keys = rebuilt.keys;
        values = rebuilt.values;
        trees = rebuilt.trees;
        size = rebuilt.size;
        mask = rebuilt.mask;
    }

    public long getOrDefault(long key, long defaultValue) {
        int h = hash.applyAsInt(key) & mask;
        long[] kVec = keys[h];

        if (kVec == null) return defaultValue;

        int found = find(kVec, key);
        if (found == KEY_NOT_FOUND_RESULT) return defaultValue;

        return kVec[0] < 0 ? trees.val[found] : values[h][found - 1];
    }

    public long merge(long key, long value, LongBinaryOperator remappingFunction) {
        Objects.requireNonNull(remappingFunction);

        int h = hash.applyAsInt(key) & mask;
        long[] kVec = keys[h];

        if (kVec != null) {
            int found = find(kVec, key);
            if (found != KEY_NOT_FOUND_RESULT) {
                long oldValue = kVec[0] < 0 ? trees.val[found] : values[h][found - 1];

                long newValue = remappingFunction.applyAsLong(oldValue, value);

                if (kVec[0] < 0) {
                    trees.val[found] = newValue;
                } else {
                    values[h][found - 1] = newValue;
                }
                return newValue;
            }
        }

        put(key, value);
        return value;
    }

    public PrimitiveIterator.OfLong keyIterator() {
        return new MapLongIterator(false);
    }

    public PrimitiveIterator.OfLong valueIterator() {
        return new MapLongIterator(true);
    }

    public Iterator<Entryi64i64> entryIterator() {
        return new Iterator<Entryi64i64>() {
            private final Entryi64i64 e = new Entryi64i64(0, 0);

            private int bucket = -1;
            private int index;
            private int currentCount;
            private boolean currentIsTree;

            private long[] treeKeys;
            private long[] treeValues;

            @Override
            public boolean hasNext() {
                if (index < currentCount) return true;

                while (++bucket < keys.length) {
                    long[] kVec = keys[bucket];
                    if (kVec == null) continue;

                    int count = (int) kVec[0];
                    if (count == 0) continue;

                    index = 0;

                    if (count > 0) {
                        currentCount = count;
                        currentIsTree = false;
                        return true;
                    }

                    currentCount = -count;
                    currentIsTree = true;

                    if (treeKeys == null || treeKeys.length < currentCount) {
                        treeKeys = new long[currentCount];
                        treeValues = new long[currentCount];
                    }

                    trees.dump((int) kVec[1], treeKeys, treeValues, 0);
                    return true;
                }
                return false;
            }

            @Override
            public Entryi64i64 next() {
                if (!hasNext()) throw new NoSuchElementException();
                int i = index++;
                if (currentIsTree) e.set(treeKeys[i], treeValues[i]);
                else e.set(keys[bucket][i + 1], values[bucket][i]);

                return e;
            }
        };
    }
    
    private static class Entryi64i64 {
        private long k, v;
        
        public Entryi64i64(long a, long b) { k=a; v=b; }
        
        public long getKey() { return k; }
        public long getValue() { return v; }
        public void set(long a, long b) { k=a; v=b; }
    }

    private final class MapLongIterator implements PrimitiveIterator.OfLong {
        private final boolean iterateValues;

        private int bucket = -1;
        private int index;
        private int currentCount;
        private boolean currentIsTree;

        private long[] treeKeys;
        private long[] treeValues;

        MapLongIterator(boolean iterateValues) {
            this.iterateValues = iterateValues;
        }

        @Override
        public boolean hasNext() {
            if (index < currentCount) return true;

            while (++bucket < keys.length) {
                long[] kVec = keys[bucket];
                if (kVec == null) continue;

                int count = (int) kVec[0];
                if (count == 0) continue;

                index = 0;

                if (count > 0) {
                    currentCount = count;
                    currentIsTree = false;
                    return true;
                }

                currentCount = -count;
                currentIsTree = true;

                if (treeKeys == null || treeKeys.length < currentCount) {
                    treeKeys = new long[currentCount];
                    treeValues = new long[currentCount];
                }

                trees.dump((int) kVec[1], treeKeys, treeValues, 0);
                return true;
            }
            return false;
        }

        @Override
        public long nextLong() {
            if (!hasNext()) throw new NoSuchElementException();
            int i = index++;
            if (currentIsTree) return iterateValues ? treeValues[i] : treeKeys[i];
            return iterateValues ? values[bucket][i] : keys[bucket][i + 1];
        }
    }
}

class AvlPooli64 {
    long[] key;
    long[] val;
    int[] l, r;      // l[] doubles as the free-list "next" for freed nodes
    byte[] h;        // node 0 is the NIL sentinel with height 0
    int cnt = 1;     // next fresh index
    int freeHead = 0;
    public boolean changed;

    public AvlPooli64(int cap) {
        cap = Math.max(cap, 2);
        key = new long[cap]; val = new long[cap];
        l = new int[cap]; r = new int[cap]; h = new byte[cap];
    }

    private int alloc(long k, long v) {
        int t;
        if (freeHead != 0) { t = freeHead; freeHead = l[t]; }
        else {
            if (cnt == key.length) grow();
            t = cnt++;
        }
        key[t] = k; val[t] = v; l[t] = 0; r[t] = 0; h[t] = 1;
        return t;
    }

    private void free(int t) { l[t] = freeHead; freeHead = t; }

    private void grow() {
        int n = key.length << 1;
        key = Arrays.copyOf(key, n); val = Arrays.copyOf(val, n);
        l = Arrays.copyOf(l, n); r = Arrays.copyOf(r, n); h = Arrays.copyOf(h, n);
    }

    private void upd(int t) {
        int a = h[l[t]], b = h[r[t]];
        h[t] = (byte) ((a > b ? a : b) + 1);
    }

    private int rotR(int t) {
        int x = l[t];
        l[t] = r[x]; r[x] = t;
        upd(t); upd(x);
        return x;
    }

    private int rotL(int t) {
        int x = r[t];
        r[t] = l[x]; l[x] = t;
        upd(t); upd(x);
        return x;
    }

    private int balance(int t) {
        int bf = h[l[t]] - h[r[t]];
        if (bf > 1) {
            int a = l[t];
            if (h[l[a]] < h[r[a]]) l[t] = rotL(a);
            return rotR(t);
        }
        if (bf < -1) {
            int a = r[t];
            if (h[r[a]] < h[l[a]]) r[t] = rotR(a);
            return rotL(t);
        }
        upd(t);
        return t;
    }

    /** Returns the node index holding k, or 0. */
    public int find(int t, long k) {
        while (t != 0) {
            long c = key[t];
            if (k < c) t = l[t];
            else if (k > c) t = r[t];
            else return t;
        }
        return 0;
    }

    public int put(int t, long k, long v) {
        changed = false;
        return put0(t, k, v);
    }

    // NOTE: never write "l[t] = put0(...)": alloc() may reallocate l[], and Java
    // evaluates the array reference BEFORE the call, so the store would hit the old array.
    private int put0(int t, long k, long v) {
        if (t == 0) { changed = true; return alloc(k, v); }
        long c = key[t];
        if (k < c) { int s = put0(l[t], k, v); l[t] = s; }
        else if (k > c) { int s = put0(r[t], k, v); r[t] = s; }
        else { val[t] = v; return t; }
        return balance(t);
    }

    public int remove(int t, long k) {
        changed = false;
        return remove0(t, k);
    }

    private int remove0(int t, long k) {
        if (t == 0) return 0;
        long c = key[t];
        if (k < c) { int s = remove0(l[t], k); l[t] = s; }
        else if (k > c) { int s = remove0(r[t], k); r[t] = s; }
        else {
            changed = true;
            if (l[t] == 0 || r[t] == 0) {
                int s = l[t] == 0 ? r[t] : l[t];
                free(t);
                return s;
            }
            int m = r[t];
            while (l[m] != 0) m = l[m];
            key[t] = key[m]; val[t] = val[m];
            int s = removeMin(r[t]);
            r[t] = s;
        }
        return balance(t);
    }

    private int removeMin(int t) {
        if (l[t] == 0) { int s = r[t]; free(t); return s; }
        int s = removeMin(l[t]);
        l[t] = s;
        return balance(t);
    }

    int dump(int t, long[] ks, long[] vs, int p) {
        if (t == 0) return p;
        p = dump(l[t], ks, vs, p);
        ks[p] = key[t]; vs[p] = val[t]; p++;
        return dump(r[t], ks, vs, p);
    }

    void reset() { cnt = 1; freeHead = 0; }

    // ---------- test ----------
    private int check(int t, long lo, long hi) {
        if (t == 0) return 0;
        if (key[t] <= lo || key[t] >= hi) throw new AssertionError("BST order");
        int a = check(l[t], lo, key[t]), b = check(r[t], key[t], hi);
        if (Math.abs(a - b) > 1) throw new AssertionError("AVL balance");
        int hh = Math.max(a, b) + 1;
        if (h[t] != hh) throw new AssertionError("height");
        return hh;
    }
}

class Hashi64i32 {
    private Hashi64i32() {}

    public static LongToIntFunction low32() {
        return v -> (int) v;
    }

    public static LongToIntFunction high32() {
        return v -> (int) (v >>> 32);
    }

    public static LongToIntFunction javaBasicXorFold() {
        return Long::hashCode;
    }

    public static LongToIntFunction randomXorMultiplicative() {
        long r = ThreadLocalRandom.current().nextLong();
        return v -> fold((v ^ r) * 0x9e3779b97f4a7c15L);
    }

    public static LongToIntFunction wang64() {
        return v -> {
            long z = v;
            z = (~z) + (z << 21);
            z ^= z >>> 24;
            z = (z + (z << 3)) + (z << 8);
            z ^= z >>> 14;
            z = (z + (z << 2)) + (z << 4);
            z ^= z >>> 28;
            z += z << 31;
            return fold(z);
        };
    }

    public static LongToIntFunction murmur3() {
        return v -> fold(murmur3Finalizer(v));
    }

    public static LongToIntFunction splitMix64() {
        return v -> fold(splitMixFinalizer(v));
    }

    public static LongToIntFunction xxHash64Avalanche() {
        return v -> {
            long z = v;
            z ^= z >>> 33;
            z *= 0xc2b2ae3d27d4eb4fL;
            z ^= z >>> 29;
            z *= 0x165667b19e3779f9L;
            z ^= z >>> 32;
            return fold(z);
        };
    }

    public static LongToIntFunction fnv1a64() {
        return v -> {
            long h = 0xcbf29ce484222325L;
            for (int i = 0; i < 8; i++) {
                h ^= (v >>> (i * 8)) & 0xffL;
                h *= 0x100000001b3L;
            }
            return fold(h);
        };
    }

    public static LongToIntFunction murmur64A(long seed) {
        return v -> {
            final long m = 0xc6a4a7935bd1e995L;
            final int r = 47;

            long h = seed ^ 8L;
            long k = v;

            k *= m;
            k ^= k >>> r;
            k *= m;

            h ^= k;
            h *= m;

            h ^= h >>> r;
            h *= m;
            h ^= h >>> r;

            return fold(h);
        };
    }

    public static LongToIntFunction seededSplitMix64(long seed) {
        return v -> fold(splitMixFinalizer(v + seed));
    }

    public static LongToIntFunction seededMurmur3(long seed) {
        return v -> fold(murmur3Finalizer(v ^ seed));
    }

    public static LongToIntFunction randomSeededSplitMix64() {
        long seed = ThreadLocalRandom.current().nextLong();
        return seededSplitMix64(seed);
    }


    public static LongToIntFunction randomSeededMurmur3() {
        long seed = ThreadLocalRandom.current().nextLong();
        return seededMurmur3(seed);
    }

    public static LongToIntFunction sipHash24(long k0, long k1) {
        return v -> sipHash24ToInt(v, k0, k1);
    }

    public static LongToIntFunction randomSipHash24() {
        SecureRandom random = new SecureRandom();
        long k0 = random.nextLong();
        long k1 = random.nextLong();
        return sipHash24(k0, k1);
    }

    private static int fold(long z) {
        return (int) (z ^ (z >>> 32));
    }

    private static long murmur3Finalizer(long z) {
        z ^= z >>> 33;
        z *= 0xff51afd7ed558ccdL;
        z ^= z >>> 33;
        z *= 0xc4ceb9fe1a85ec53L;
        z ^= z >>> 33;
        return z;
    }

    private static long splitMixFinalizer(long z) {
        z = (z ^ (z >>> 30)) * 0xbf58476d1ce4e5b9L;
        z = (z ^ (z >>> 27)) * 0x94d049bb133111ebL;
        z ^= z >>> 31;
        return z;
    }

    private static int sipHash24ToInt(long value, long k0, long k1) {
        long[] s = {
            0x736f6d6570736575L ^ k0,
            0x646f72616e646f6dL ^ k1,
            0x6c7967656e657261L ^ k0,
            0x7465646279746573L ^ k1
        };

        s[3] ^= value;
        sipRounds(s, 2);
        s[0] ^= value;

        long last = 8L << 56;
        s[3] ^= last;
        sipRounds(s, 2);
        s[0] ^= last;

        s[2] ^= 0xff;
        sipRounds(s, 4);

        return fold(s[0] ^ s[1] ^ s[2] ^ s[3]);
    }

    private static void sipRounds(long[] s, int count) {
        for (int i = 0; i < count; i++) {
            s[0] += s[1];
            s[1] = Long.rotateLeft(s[1], 13);
            s[1] ^= s[0];
            s[0] = Long.rotateLeft(s[0], 32);

            s[2] += s[3];
            s[3] = Long.rotateLeft(s[3], 16);
            s[3] ^= s[2];

            s[0] += s[3];
            s[3] = Long.rotateLeft(s[3], 21);
            s[3] ^= s[0];

            s[2] += s[1];
            s[1] = Long.rotateLeft(s[1], 17);
            s[1] ^= s[2];
            s[2] = Long.rotateLeft(s[2], 32);
        }
    }
}

public class PerfectMap {
    public static void main(String[] args) {
        // Random rnd = new Random(1312312);
        for (int round = 0; round < 1000; round++) {
            PerfectMapi64i64 m = new PerfectMapi64i64(16, k -> (int)k);
            // HashMap<Long, Long> ref = new HashMap<>();
            for (int i = 0; i < 200000; i++) {
                long k = 600000 + (i%33333);
                switch (i%3) {
                    case 0 -> { long v = i^323928; m.put(k, v); }
                    case 1 -> { m.remove(k); }
                    default -> {
                    }
                }
            }

            int n = 3;
        }
    }
}

