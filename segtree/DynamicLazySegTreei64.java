import java.util.Objects;
import java.util.function.LongBinaryOperator;
import java.util.function.LongPredicate;

public class DynamicLazySegTreei64 {
    @FunctionalInterface
    public interface FSMapper {
        long apply(long f, long aggregate, long length);
    }

    private static final int NULLPTR = -1;
    private static final int ROOT = 0;

    private final long size;
    private final LongBinaryOperator op;
    private final long e;
    private final FSMapper mapping;
    private final LongBinaryOperator composition;
    private final long id;

    private final IntMutList lp = new IntMutList();
    private final IntMutList rp = new IntMutList();
    private final LongMutList value = new LongMutList();
    private final LongMutList lazy = new LongMutList();

    public DynamicLazySegTreei64(
        int b,
        LongBinaryOperator op,
        long e,
        FSMapper mapping,
        LongBinaryOperator composition,
        long id
    ) {
        if (b < 0 || b > 62) {
            throw new IllegalArgumentException("b must be in [0, 62]: " + b);
        }

        this.size = 1L << b;
        this.op = Objects.requireNonNull(op, "op");
        this.e = e;
        this.mapping = Objects.requireNonNull(mapping, "mapping");
        this.composition = Objects.requireNonNull(composition, "composition");
        this.id = id;

        newNode();
    }

    public long size() {
        return size;
    }

    public void set(long p, long x) {
        exclusiveRangeCheck(p);
        setRec(ROOT, 0, size, p, x);
    }

    private void setRec(int node, long lo, long hi, long p, long x) {
        if (hi - lo == 1) {
            value.set(node, x);
            return;
        }

        long mid = midpoint(lo, hi);
        push(node, mid - lo);
        if (p < mid) {
            setRec(ensureChild(lp, node), lo, mid, p, x);
        } else {
            setRec(ensureChild(rp, node), mid, hi, p, x);
        }
        pull(node);
    }

    public long get(long p) {
        exclusiveRangeCheck(p);
        return prodRec(ROOT, 0, size, p, p + 1, id);
    }

    public void apply(long p, long f) {
        exclusiveRangeCheck(p);
        if (f != id) {
            applyRec(ROOT, 0, size, p, p + 1, f);
        }
    }

    public void apply(long l, long r, long f) {
        rangeCheck(l, r);
        if (l != r && f != id) {
            applyRec(ROOT, 0, size, l, r, f);
        }
    }

    private void applyRec(int node, long lo, long hi, long l, long r, long f) {
        if (l <= lo && hi <= r) {
            applyToNode(node, f, hi - lo);
            return;
        }

        long mid = midpoint(lo, hi);
        push(node, mid - lo);
        if (l < mid) {
            applyRec(ensureChild(lp, node), lo, mid, l, r, f);
        }
        if (mid < r) {
            applyRec(ensureChild(rp, node), mid, hi, l, r, f);
        }
        pull(node);
    }

    public long prod(long l, long r) {
        rangeCheck(l, r);
        return l == r ? e : prodRec(ROOT, 0, size, l, r, id);
    }

    private long prodRec(
        int node, long lo, long hi, long l, long r, long carry
    ) {
        if (r <= lo || hi <= l) return e;
        if (node == NULLPTR && carry == id) return e;
        if (l <= lo && hi <= r) return effectiveValue(node, carry, hi - lo);

        long mid = midpoint(lo, hi);
        long next = childCarry(node, carry);
        return op.applyAsLong(
            prodRec(child(lp, node), lo, mid, l, r, next),
            prodRec(child(rp, node), mid, hi, l, r, next)
        );
    }

    public long allProd() {
        return value.get(ROOT);
    }

    public long maxRight(long l, LongPredicate f) {
        inclusiveRangeCheck(l);
        predicateCheck(f);
        if (l == size) return size;

        long[] acc = {e};
        long result = maxRightRec(ROOT, 0, size, l, id, acc, f);
        return result == -1 ? size : result;
    }

    private long maxRightRec(
        int node, long lo, long hi, long l, long carry,
        long[] acc, LongPredicate f
    ) {
        if (hi <= l || (node == NULLPTR && carry == id)) return -1;

        if (l <= lo) {
            long next = op.applyAsLong(acc[0], effectiveValue(node, carry, hi - lo));
            if (f.test(next)) {
                acc[0] = next;
                return -1;
            }
            if (hi - lo == 1) return lo;
        }

        long mid = midpoint(lo, hi);
        long next = childCarry(node, carry);
        long result = maxRightRec(child(lp, node), lo, mid, l, next, acc, f);
        return result != -1
            ? result
            : maxRightRec(child(rp, node), mid, hi, l, next, acc, f);
    }

    public long minLeft(long r, LongPredicate f) {
        inclusiveRangeCheck(r);
        predicateCheck(f);
        if (r == 0) return 0;

        long[] acc = {e};
        long result = minLeftRec(ROOT, 0, size, r, id, acc, f);
        return result == -1 ? 0 : result;
    }

    private long minLeftRec(
        int node, long lo, long hi, long r, long carry,
        long[] acc, LongPredicate f
    ) {
        if (r <= lo || (node == NULLPTR && carry == id)) return -1;

        if (hi <= r) {
            long next = op.applyAsLong(effectiveValue(node, carry, hi - lo), acc[0]);
            if (f.test(next)) {
                acc[0] = next;
                return -1;
            }
            if (hi - lo == 1) return hi;
        }

        long mid = midpoint(lo, hi);
        long next = childCarry(node, carry);
        long result = minLeftRec(child(rp, node), mid, hi, r, next, acc, f);
        return result != -1
            ? result
            : minLeftRec(child(lp, node), lo, mid, r, next, acc, f);
    }

    private int newNode() {
        int node = lp.size();
        lp.add(NULLPTR);
        rp.add(NULLPTR);
        value.add(e);
        lazy.add(id);
        return node;
    }

    private int ensureChild(IntMutList pointers, int node) {
        int child = pointers.get(node);
        if (child == NULLPTR) {
            child = newNode();
            pointers.set(node, child);
        }
        return child;
    }

    private int child(IntMutList pointers, int node) {
        return node == NULLPTR ? NULLPTR : pointers.get(node);
    }

    private long nodeValue(int node) {
        return node == NULLPTR ? e : value.get(node);
    }

    private void pull(int node) {
        value.set(node, op.applyAsLong(nodeValue(lp.get(node)), nodeValue(rp.get(node))));
    }

    private void applyToNode(int node, long f, long length) {
        value.set(node, mapping.apply(f, value.get(node), length));
        if (length > 1) {
            lazy.set(node, compose(f, lazy.get(node)));
        }
    }

    private void push(int node, long childLength) {
        long f = lazy.get(node);
        if (f == id) return;

        applyToNode(ensureChild(lp, node), f, childLength);
        applyToNode(ensureChild(rp, node), f, childLength);
        lazy.set(node, id);
    }

    private long compose(long newer, long older) {
        if (newer == id) return older;
        if (older == id) return newer;
        return composition.applyAsLong(newer, older);
    }

    private long effectiveValue(int node, long carry, long length) {
        long x = nodeValue(node);
        return carry == id ? x : mapping.apply(carry, x, length);
    }

    private long childCarry(int node, long carry) {
        return node == NULLPTR ? carry : compose(carry, lazy.get(node));
    }

    private static long midpoint(long lo, long hi) {
        return lo + ((hi - lo) >>> 1);
    }

    private void predicateCheck(LongPredicate f) {
        Objects.requireNonNull(f, "f");
        if (!f.test(e)) {
            throw new IllegalArgumentException("The predicate must accept e.");
        }
    }

    private void rangeCheck(long l, long r) {
        if (l > r) {
            throw new IllegalArgumentException("Invalid range: [" + l + ", " + r + ")");
        }
        inclusiveRangeCheck(l);
        inclusiveRangeCheck(r);
    }

    private void exclusiveRangeCheck(long p) {
        if (p < 0 || p >= size) {
            throw new IndexOutOfBoundsException(
                "Index " + p + " is not in [0, " + size + ")."
            );
        }
    }

    private void inclusiveRangeCheck(long p) {
        if (p < 0 || p > size) {
            throw new IndexOutOfBoundsException(
                "Index " + p + " is not in [0, " + size + "]."
            );
        }
    }
}