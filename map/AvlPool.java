import java.util.*;
import java.util.stream.LongStream.LongMapMultiConsumer;

/**
 * Primitive AVL node pool: long -> long.
 * One pool holds many trees; a "tree" is just an int root (0 = empty).
 * Usage: root = pool.put(root, k, v); root = pool.remove(root, k); int n = pool.find(root, k);
 * After put/remove, check pool.changed (true if size changed: inserted new key / removed key).
 */
public class AvlPool<T> {
    long[] key;
    T[] val;
    int[] l, r;      // l[] doubles as the free-list "next" for freed nodes
    byte[] h;        // node 0 is the NIL sentinel with height 0
    int cnt = 1;     // next fresh index
    int freeHead = 0;
    public boolean changed;

    public AvlPool(int cap) {
        cap = Math.max(cap, 2);
        key = new long[cap]; val = (T[])new Object[cap];
        l = new int[cap]; r = new int[cap]; h = new byte[cap];
    }

    private int alloc(long k, T v) {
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

    public int put(int t, long k, T v) {
        changed = false;
        return put0(t, k, v);
    }

    // NOTE: never write "l[t] = put0(...)": alloc() may reallocate l[], and Java
    // evaluates the array reference BEFORE the call, so the store would hit the old array.
    private int put0(int t, long k, T v) {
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

    int dump(int t, long[] ks, T[] vs, int p) {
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

    public static void main(String[] args) {
        Random rnd = new Random(6644644);
        for (int round = 0; round < 200; round++) {
            AvlPool p = new AvlPool<Long>(2);
            TreeMap<Long, Long> ref = new TreeMap<>();
            int root = 0;
            int range = 1 + rnd.nextInt(round % 2 == 0 ? 30 : 5000);
            for (int i = 0; i < 20000; i++) {
                long k = rnd.nextInt(range), v = rnd.nextLong();
                int op = rnd.nextInt(3);
                if (op < 2) {
                    boolean had = ref.containsKey(k);
                    root = p.put(root, k, v); ref.put(k, v);
                    if (p.changed == had) throw new AssertionError("put changed");
                } else {
                    boolean had = ref.containsKey(k);
                    root = p.remove(root, k); ref.remove(k);
                    if (p.changed != had) throw new AssertionError("remove changed");
                }
                int n = p.find(root, k);
                Long e = ref.get(k);
                Object x = p.val[n];
                Long y = (Long) x;
                if ((n != 0) != (e != null) || (n != 0 && y.longValue() != e.longValue())) throw new AssertionError("find");
            }
            p.check(root, Long.MIN_VALUE, Long.MAX_VALUE);
        }
        // sequential (worst case for a plain BST) must stay logarithmic
        AvlPool p = new AvlPool(2);
        int root = 0;
        for (int i = 0; i < 1 << 20; i++) root = p.put(root, i, i);
        System.out.println("height for 2^20 sorted inserts = " + p.h[root]);
        for (int i = 0; i < 1 << 20; i += 2) root = p.remove(root, i);
        p.check(root, Long.MIN_VALUE, Long.MAX_VALUE);
        System.out.println("OK");
    }
}