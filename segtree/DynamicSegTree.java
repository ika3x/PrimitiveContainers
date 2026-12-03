import java.util.*;
import java.util.function.*;
import java.util.stream.DoubleStream;
import java.util.stream.IntStream;
import java.util.stream.LongStream;

public class DynamicSegTree<T> {
    final int B;
    final java.util.function.BinaryOperator<T> op;
    final T E;

    final int NULLPTR = -1, ROOT = 0;
    final IntMutList lp = new IntMutList();
    final IntMutList rp = new IntMutList();
    final ArrayList<T> value = new ArrayList<>();
    
    public DynamicSegTree(int b, BinaryOperator<T> op, T e) {
        this.B = b;
        this.op = op;
        this.E = e;

        lp.add(NULLPTR);
        rp.add(NULLPTR);
        value.add(E);
    }

    public long size() {
        return 1L << B;
    }

    public void set(long idx, T x) {
        exclusiveRangeCheck(idx);
        exclusiveRangeCheck(idx);
        int[] path = new int[B + 1];
        int cur = ROOT;
        path[0] = cur;
        for (int i = B-1, d=1; i >= 0; i--, d++) {
            cur = makeNodeIfAbsent(cur, ((idx >> i) & 1) == 0);
            path[d] = cur;
        }
        value.set(cur, x);
        for (int d = B-1; d >= 0; d--) {
            int n = path[d];
            value.set(n, op.apply(getNodeValue(lp.get(n)), getNodeValue(rp.get(n))));
        }
    }

    public T get(long idx) {
        exclusiveRangeCheck(idx);
        int cur = ROOT;
        for (int i = B-1; i >= 0; i--) {
            long ib = 1L << i;
            cur = ((idx & ib) == 0 ? lp : rp).get(cur);
            if (cur == NULLPTR) return E;
        }
        return value.get(cur);
    }

    public T prod(long l, long r) {
        if (l > r) {
            throw new IllegalArgumentException(
                String.format("Invalid range: [%d, %d)", l, r)
            );
        }
        inclusiveRangeCheck(l);
        inclusiveRangeCheck(r);
        if (l == r) return E;
        return prodRec(ROOT, 0L, B, l, r);
    }

    private T prodRec(int node, long lo, int i, long l, long r) {
        if (node == NULLPTR) return E;

        long hi = lo + (1L << i);
        if (r <= lo || hi <= l) return E;
        if (l <= lo && hi <= r) return value.get(node);

        long mid = lo + (1L << (i - 1));
        return op.apply(
            prodRec(lp.get(node), lo, i - 1, l, r),
            prodRec(rp.get(node), mid, i - 1, l, r)
        );
    }

    public T allProd() {
        return value.get(ROOT);
    }

    private int makeNodeIfAbsent(int node, boolean left) {
        if (left) {
            if (lp.get(node) == NULLPTR) {
                int nextIndex = lp.size();
                lp.set(node, nextIndex);
                
                lp.add(NULLPTR);
                rp.add(NULLPTR);
                value.add(E);
            }

            return lp.get(node);
        } else {
            if (rp.get(node) == NULLPTR) {
                int nextIndex = lp.size();
                rp.set(node, nextIndex);
                
                lp.add(NULLPTR);
                rp.add(NULLPTR);
                value.add(E);
            }

            return rp.get(node);
        }
    }

    public int maxRight(int l, java.util.function.Predicate<T> f) {
        inclusiveRangeCheck(l);

        if (l == size()) return l;

        T[] state = (T[]) new Object[]{E};
        int result = maxRightRec(ROOT, l, 0L, size(), state, f);

        return (result == -1) ? (int) size() : result;
    }

    private int maxRightRec(
        int node,
        long l,
        long lo,
        long hi,
        T[] state,
        java.util.function.Predicate<T> f
    ) {
        if (node == NULLPTR || hi <= l) return -1;

        if (l <= lo) {
            T next = op.apply(state[0], getNodeValue(node));

            if (f.test(next)) {
                state[0] = next;
                return -1;
            }

            if (hi - lo == 1) return (int) lo;
        }

        long mid = lo + ((hi - lo) >>> 1);

        int result = maxRightRec(
            lp.get(node),
            l,
            lo,
            mid,
            state,
            f
        );
        if (result != -1) return result;

        return maxRightRec(
            rp.get(node),
            l,
            mid,
            hi,
            state,
            f
        );
    }

    public int minLeft(int r, java.util.function.Predicate<T> f) {
        inclusiveRangeCheck(r);

        if (r == 0) return r;

        T[] state = (T[]) new Object[]{E};
        int result = minLeftRec(ROOT, r, 0L, size(), state, f);

        return (result == -1) ? 0 : result;
    }

    private int minLeftRec(
        int node,
        long r,
        long lo,
        long hi,
        T[] state,
        java.util.function.Predicate<T> f
    ) {
        if (node == NULLPTR || r <= lo) return -1;

        if (hi <= r) {
            T next = op.apply(getNodeValue(node), state[0]);

            if (f.test(next)) {
                state[0] = next;
                return -1;
            }

            if (hi - lo == 1) return (int) hi;
        }

        long mid = lo + ((hi - lo) >>> 1);

        int result = minLeftRec(
            rp.get(node),
            r,
            mid,
            hi,
            state,
            f
        );
        if (result != -1) return result;

        return minLeftRec(
            lp.get(node),
            r,
            lo,
            mid,
            state,
            f
        );
    }

    private T getNodeValue(int node) {
        return (node == NULLPTR) ? E : value.get(node);
    }

    private void exclusiveRangeCheck(long p) {
        if (p < 0 || p >= size()) {
            throw new IndexOutOfBoundsException(
                String.format("Index %d out of bounds for the range [%d, %d).", p, 0, size())
            );
        }
    }

    private void inclusiveRangeCheck(long p) {
        if (p < 0 || p > size()) {
            throw new IndexOutOfBoundsException(
                String.format("Index %d out of bounds for the range [%d, %d].", p, 0, size())
            );
        }
    }
}
