import java.util.*;
import java.util.function.*;
import java.util.stream.*;

public class AnotherMap<T> {;
    static final int KEY_NOT_FOUND_RESULT = 0;

    private AvlPool trees;

    private long[][] keys;
    private T[][] values;
    private int size = 0, mask;
    private final LongToIntFunction hash;
    
    public AnotherMap(int expected, LongToIntFunction hashFunction) {
        int initCap = 2;
        while (initCap < (expected << 1)) initCap <<= 1;

        keys = new long[initCap][];
        trees = new AvlPool<T>(8);

        mask = initCap - 1;
        values = (T[][])new Object[initCap][];
        hash = hashFunction;
    }

    private void putInternal(long key, T value) {
        int h = hash.applyAsInt(key) & mask;

        if (keys[h] == null) {
            keys[h] = new long[3]; 
            values[h] = (T[])new Object[2];
        }
        long[] kVec = keys[h];  
        T[] vVec = values[h];  
        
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
            T[] vVec = values[h]; 
            int fRes = find(kVec, key);
            
            if (fRes != KEY_NOT_FOUND_RESULT) {
                kVec[fRes] = kVec[(int) kVec[0]];
                vVec[fRes - 1] = vVec[(int) kVec[0] - 1];
                kVec[0]--;
                size--;
            }
        }
    }

    public void put(long key, T value) {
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

    public T get(long key) {
        int h = hash.applyAsInt(key) & mask;
        int fRes;
        if (keys[h] == null || (fRes = find(keys[h], key)) == KEY_NOT_FOUND_RESULT) {
            throw new NoSuchElementException("Key " + key + " not found.");
        } else if (keys[h][0] >= 0) {
            return values[h][fRes-1];
        } else {
            return (T)trees.val[fRes];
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
            values[index] = (T[])new Object[2];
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
            T[] vVec = values[index];
            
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

        AnotherMap<T> rebuilt = new AnotherMap<>(newCapacity >>> 1, hash);

        long[] dumpedKeys = null;
        T[] dumpedValues = null;

        for (int bucket = 0; bucket < keys.length; bucket++) {
            long[] kVec = keys[bucket];

            if (kVec == null) {
                continue;
            }

            int count = (int) kVec[0];

            if (count >= 0) {
                T[] vVec = values[bucket];

                for (int i = 0; i < count; i++) {
                    rebuilt.putInternal(kVec[i + 1], vVec[i]);
                }
            } else {
                count = -count;

                if (dumpedKeys == null || dumpedKeys.length < count) {
                    dumpedKeys = new long[count];
                    dumpedValues = (T[])new Object[count];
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

    public static void main(String[] args) {
        // Random rnd = new Random(1312312);
        // for (int round = 0; round < 150; round++) {
        //     AnotherMap<Long> m = new AnotherMap<>(16, k -> (int)k);
        //     HashMap<Long, Long> ref = new HashMap<>();
        //     for (int i = 0; i < 200000; i++) {
        //         long k = rnd.nextInt(600000);
        //         switch (rnd.nextInt(3)) {
        //             case 0 -> { long v = rnd.nextLong(); m.put(k, v); ref.put(k, v); }
        //             case 1 -> { m.remove(k); ref.remove(k); }
        //             default -> {
        //                 if (m.containsKey(k) != ref.containsKey(k)) throw new AssertionError("contains");
        //                 if (ref.containsKey(k) && !m.get(k).equals(ref.get(k))) throw new AssertionError("get");
        //             }
        //         }

        //         if (i == 150000) {
        //             rnd.nextBoolean();
        //         }
        //     }
        // }

        Random rnd = new Random(1312312);
        for (int round = 0; round < 150; round++) {
            AnotherMap<Long> m = new AnotherMap<>(16, k -> (int)k);
            // HashMap<Long, Long> ref = new HashMap<>();
            for (int i = 0; i < 200000; i++) {
                long k = rnd.nextInt(600000);
                switch (rnd.nextInt(3)) {
                    case 0 -> { long v = rnd.nextLong(); m.put(k, v);}
                    case 1 -> { m.remove(k); }
                    default -> {
                    }
                }
            }
        }
    }
}
