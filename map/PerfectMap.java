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

    // x/128
    public static final long DEFAULT_EXTEND_THRESHOLD = 128L;
    public static final long DEFAULT_SHRINK_THRESHOLD = 32L;
    private long extend, shrink;

    // 2^x
    public static final int DEFAULT_EXTEND_MULTIPLIER = 1;
    // 2^-x
    public static final int DEFAULT_SHRINK_MULTIPLIER = 1;
    private int extendMult, shrinkMult;

    private AvlPooli64 trees;

    private long[][] keys;
    private long[][] values;
    private int size = 0, mask;
    
    public PerfectMapi64i64(int expected, long extT, long shrT, int extM, int shrM) {
        int initCap = 2;
        while (initCap < (expected << 1)) initCap <<= 1;

        keys = new long[initCap][];
        trees = new AvlPooli64(8);

        mask = initCap - 1;
        values = new long[initCap][];

        extend = extT;
        shrink = shrT;
        extendMult = extM;
        shrinkMult = shrM;
    }

    public PerfectMapi64i64(int expected) {
        this(expected,
             DEFAULT_EXTEND_THRESHOLD,
             DEFAULT_SHRINK_THRESHOLD,
             DEFAULT_EXTEND_MULTIPLIER,
             DEFAULT_SHRINK_MULTIPLIER
        ); 
    }

    public PerfectMapi64i64() {
        this(4);
    }

    // many built-in hashers at class Hashi64i32
    // default: randomSeededSplitMix64
    public int hash(long key) {
        return Hashi64i32.randomSeededSplitMix64(key);
    }

    private void putInternal(long key, long value) {
        int h = hash(key) & mask;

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
        int h = hash(key) & mask;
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
        if (size != oldSize && ((long)size << 7) >= (keys.length * extend)) {
            if ((Integer.MAX_VALUE >> extendMult) < keys.length) {
                throw new IllegalStateException("Maximum capacity reached.");
            }

            rehash(keys.length << extendMult);
        }
    }

    public void remove(long key) {
        int oldSize = size;

        removeInternal(key);

        int cap = keys.length;

        if (size != oldSize && cap >= 8 && ((long)size << 7) <= cap * shrink) {
            rehash(Math.max(cap >>> shrinkMult, 4));
        }
    }

    public boolean containsKey(long key) {
        int h = hash(key) & mask;
        if (keys[h] == null) return false;

        int fRes = find(keys[h], key);
        return fRes != KEY_NOT_FOUND_RESULT;
    }

    public long get(long key) {
        int h = hash(key) & mask;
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

        PerfectMapi64i64 rebuilt = new PerfectMapi64i64(newCapacity >>> 1);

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
        int h = hash(key) & mask;
        long[] kVec = keys[h];

        if (kVec == null) return defaultValue;

        int found = find(kVec, key);
        if (found == KEY_NOT_FOUND_RESULT) return defaultValue;

        return kVec[0] < 0 ? trees.val[found] : values[h][found - 1];
    }

    public long merge(long key, long value, LongBinaryOperator remappingFunction) {
        Objects.requireNonNull(remappingFunction);

        int h = hash(key) & mask;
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
    private static final SecureRandom SR = new SecureRandom();
    public static final long
        RANDOM_64_1 = SR.nextLong(),
        RANDOM_64_2 = SR.nextLong(),
        RANDOM_BIG_ABS = (SR.nextBoolean() ? 1 : -1) * SR.nextLong(1L << 50, 1L << 61);
    private Hashi64i32() {}

    public static int low32(long x) {
        return (int) x;
    }

    public static int high32(long x) {
        return (int) (x >>> 32);
    }

    // Long.hashCode()
    public static int xorFold(long x) {
        return (int) (x ^ (x >>> 32));
    }
    
    public static int multiplicative(long x) {
        return (int) xorFold(x * 0x9e3779b97f4a7c15L);
    }

    public static int randomXorMultiplicative(long x) {
        return (int) xorFold((x ^ RANDOM_64_1) * (RANDOM_BIG_ABS | 1));
    }

    static int randomMulShift(long x) {
        return (int) ((x * (RANDOM_64_1 | 1) + RANDOM_64_2) >>> 32);
    }

    public static int fibonacciHigh32(long x) {
        return (int) ((x * 0x9e3779b97f4a7c15L) >>> 32);
    }

    public static int murmur3(long x) {
        x ^= x >>> 33;
        x *= 0xff51afd7ed558ccdL;
        x ^= x >>> 33;
        x *= 0xc4ceb9fe1a85ec53L;
        x ^= x >>> 33;
        return xorFold(x);
    }

    public static int splitMix64(long x) {
        x ^= x >>> 30;
        x *= 0xbf58476d1ce4e5b9L;
        x ^= x >>> 27;
        x *= 0x94d049bb133111ebL;
        x ^= x >>> 31;
        return xorFold(x);
    }

    public static int xxHashAvalanche(long x) {
        x ^= x >>> 33;
        x *= 0xc2b2ae3d27d4eb4fL;
        x ^= x >>> 29;
        x *= 0x165667b19e3779f9L;
        x ^= x >>> 32;
        return xorFold(x);
    }

    public static int wyhash(long x) {
        x ^= x >>> 32;
        x *= 0xd6e8feb86659fd93L;
        x ^= x >>> 32;
        x *= 0xd6e8feb86659fd93L;
        x ^= x >>> 32;
        return xorFold(x);
    }

    public static int lea64(long x) {
        x ^= x >>> 32;
        x *= 0xdaba0b6eb09322e3L;
        x ^= x >>> 32;
        x *= 0xdaba0b6eb09322e3L;
        x ^= x >>> 32;
        return xorFold(x);
    }

   public static int wang64to32(long x) {
        x = (~x) + (x << 18);
        x ^= x >>> 31;
        x *= 21;
        x ^= x >>> 11;
        x += x << 6;
        x ^= x >>> 22;
        return (int) x;
    }

    public static int moremur(long x) {
        x ^= x >>> 27;
        x *= 0x3c79ac492ba7b653L;
        x ^= x >>> 33;
        x *= 0x1c69b3f74ac4ae35L;
        x ^= x >>> 27;
        return xorFold(x);
    }

    public static int rrmxmx(long x) {
        x ^= Long.rotateRight(x, 49) ^ Long.rotateRight(x, 24);
        x *= 0x9fb21c651e98df25L;
        x ^= x >>> 28;
        x *= 0x9fb21c651e98df25L;
        x ^= x >>> 28;
        return xorFold(x);
    }

    public static int sipHash24(long k0, long k1, long value) {
        long v0 = 0x736f6d6570736575L ^ k0;
        long v1 = 0x646f72616e646f6dL ^ k1;
        long v2 = 0x6c7967656e657261L ^ k0;
        long v3 = 0x7465646279746573L ^ k1;

        for (int block = 0; block < 2; block++) {
            long m = (block == 0) ? value : 0x0800000000000000L;

            v3 ^= m;

            // 2
            for (int round = 0; round < 2; round++) {
                v0 += v1;
                v1 = Long.rotateLeft(v1, 13);
                v1 ^= v0;
                v0 = Long.rotateLeft(v0, 32);

                v2 += v3;
                v3 = Long.rotateLeft(v3, 16);
                v3 ^= v2;

                v0 += v3;
                v3 = Long.rotateLeft(v3, 21);
                v3 ^= v0;

                v2 += v1;
                v1 = Long.rotateLeft(v1, 17);
                v1 ^= v2;
                v2 = Long.rotateLeft(v2, 32);
            }

            v0 ^= m;
        }

        v2 ^= 0xffL;

        // 4
        for (int round = 0; round < 4; round++) {
            v0 += v1;
            v1 = Long.rotateLeft(v1, 13);
            v1 ^= v0;
            v0 = Long.rotateLeft(v0, 32);

            v2 += v3;
            v3 = Long.rotateLeft(v3, 16);
            v3 ^= v2;

            v0 += v3;
            v3 = Long.rotateLeft(v3, 21);
            v3 ^= v0;

            v2 += v1;
            v1 = Long.rotateLeft(v1, 17);
            v1 ^= v2;
            v2 = Long.rotateLeft(v2, 32);
        }

        return xorFold(v0 ^ v1 ^ v2 ^ v3);
    }

    public static int randomSeededSplitMix64(long x) {
        return splitMix64(x + RANDOM_64_1);
    }

    public static int randomSeededMurmur3(long x) {
        return murmur3(x ^ RANDOM_64_1);
    }

    public static int randomSeededMoremur(long x) {
        return moremur(x ^ RANDOM_64_1);
    }

    public static int randomSeededXxHashAvalanche(long x) {
        return xxHashAvalanche(x + RANDOM_64_1);
    }

    public static int randomSeededWang64to32(long x) {
        return wang64to32(x ^ RANDOM_64_1);
    }

    public static int randomSeededWyhash(long x) {
        return wyhash(x + RANDOM_64_1);
    }

    public static int randomSeededLea64(long x) {
        return lea64(x + RANDOM_64_1);
    }

    public static int randomSeededRrmxmx(long x) {
        return rrmxmx(x ^ RANDOM_64_1);
    }

    public static int randomKeySipHash24(long x) {
        return sipHash24(RANDOM_64_1, RANDOM_64_2, x);
    }

    // test
    public static int _test_supply0(long x) {
        return 0;
    }
}

public class PerfectMap {
    public static void main(String[] args) {
        // Random rnd = new Random(1312312);
        for (int round = 0; round < 1000; round++) {
            PerfectMapi64i64 m = new PerfectMapi64i64();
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

