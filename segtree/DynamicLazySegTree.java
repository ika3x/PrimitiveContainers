import java.util.ArrayList;
import java.util.Objects;
import java.util.function.BinaryOperator;
import java.util.function.Predicate;

public class DynamicLazySegTree<T> {
    @FunctionalInterface
    public interface FSMapper<T> {
        T apply(T f, T aggregate, long length);
    }

    private static final int NULLPTR = -1;
    private static final int ROOT = 0;
    private static final long NOT_FOUND = -1L;

    private final long size;
    private final BinaryOperator<T> op;
    private final T e;
    private final FSMapper<T> mapping;
    private final BinaryOperator<T> composition;
    private final T id;

    private final IntMutList lp = new IntMutList();
    private final IntMutList rp = new IntMutList();
    private final ArrayList<T> value = new ArrayList<>();
    private final ArrayList<T> lazy = new ArrayList<>();

    private static final class Accumulator<T> {
        T value;

        Accumulator(T value) {
            this.value = value;
        }
    }

    public DynamicLazySegTree(
        int b,
        BinaryOperator<T> op,
        T e,
        FSMapper<T> mapping,
        BinaryOperator<T> composition,
        T id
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

    public void set(long p, T x) {
        exclusiveRangeCheck(p);
        setRec(ROOT, 0, size, p, x);
    }

    private void setRec(int node, long lo, long hi, long p, T x) {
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

    public T get(long p) {
        exclusiveRangeCheck(p);
        return prodRec(ROOT, 0, size, p, p + 1, id);
    }

    public void apply(long p, T f) {
        exclusiveRangeCheck(p);
        if (!isIdentity(f)) {
            applyRec(ROOT, 0, size, p, p + 1, f);
        }
    }

    public void apply(long l, long r, T f) {
        rangeCheck(l, r);
        if (l != r && !isIdentity(f)) {
            applyRec(ROOT, 0, size, l, r, f);
        }
    }

    private void applyRec(int node, long lo, long hi, long l, long r, T f) {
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

    public T prod(long l, long r) {
        rangeCheck(l, r);
        return l == r ? e : prodRec(ROOT, 0, size, l, r, id);
    }

    private T prodRec(int node, long lo, long hi, long l, long r, T carry) {
        if (r <= lo || hi <= l) return e;
        if (node == NULLPTR && isIdentity(carry)) return e;
        if (l <= lo && hi <= r) return effectiveValue(node, carry, hi - lo);

        long mid = midpoint(lo, hi);
        T next = childCarry(node, carry);
        return op.apply(
            prodRec(child(lp, node), lo, mid, l, r, next),
            prodRec(child(rp, node), mid, hi, l, r, next)
        );
    }

    public T allProd() {
        return value.get(ROOT);
    }

    public long maxRight(long l, Predicate<? super T> f) {
        inclusiveRangeCheck(l);
        predicateCheck(f);
        if (l == size) return size;

        Accumulator<T> acc = new Accumulator<>(e);
        long result = maxRightRec(ROOT, 0, size, l, id, acc, f);
        return result == NOT_FOUND ? size : result;
    }

    private long maxRightRec(
        int node, long lo, long hi, long l, T carry,
        Accumulator<T> acc, Predicate<? super T> f
    ) {
        if (hi <= l || (node == NULLPTR && isIdentity(carry))) {
            return NOT_FOUND;
        }

        if (l <= lo) {
            T next = op.apply(acc.value, effectiveValue(node, carry, hi - lo));
            if (f.test(next)) {
                acc.value = next;
                return NOT_FOUND;
            }
            if (hi - lo == 1) return lo;
        }

        long mid = midpoint(lo, hi);
        T next = childCarry(node, carry);
        long result = maxRightRec(child(lp, node), lo, mid, l, next, acc, f);
        return result != NOT_FOUND
            ? result
            : maxRightRec(child(rp, node), mid, hi, l, next, acc, f);
    }

    public long minLeft(long r, Predicate<? super T> f) {
        inclusiveRangeCheck(r);
        predicateCheck(f);
        if (r == 0) return 0;

        Accumulator<T> acc = new Accumulator<>(e);
        long result = minLeftRec(ROOT, 0, size, r, id, acc, f);
        return result == NOT_FOUND ? 0 : result;
    }

    private long minLeftRec(
        int node, long lo, long hi, long r, T carry,
        Accumulator<T> acc, Predicate<? super T> f
    ) {
        if (r <= lo || (node == NULLPTR && isIdentity(carry))) {
            return NOT_FOUND;
        }

        if (hi <= r) {
            T next = op.apply(effectiveValue(node, carry, hi - lo), acc.value);
            if (f.test(next)) {
                acc.value = next;
                return NOT_FOUND;
            }
            if (hi - lo == 1) return hi;
        }

        long mid = midpoint(lo, hi);
        T next = childCarry(node, carry);
        long result = minLeftRec(child(rp, node), mid, hi, r, next, acc, f);
        return result != NOT_FOUND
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

    private T nodeValue(int node) {
        return node == NULLPTR ? e : value.get(node);
    }

    private void pull(int node) {
        value.set(node, op.apply(nodeValue(lp.get(node)), nodeValue(rp.get(node))));
    }

    private void applyToNode(int node, T f, long length) {
        value.set(node, mapping.apply(f, value.get(node), length));
        if (length > 1) {
            lazy.set(node, compose(f, lazy.get(node)));
        }
    }

    private void push(int node, long childLength) {
        T f = lazy.get(node);
        if (isIdentity(f)) return;

        applyToNode(ensureChild(lp, node), f, childLength);
        applyToNode(ensureChild(rp, node), f, childLength);
        lazy.set(node, id);
    }

    private boolean isIdentity(T f) {
        return Objects.equals(f, id);
    }

    private T compose(T newer, T older) {
        if (isIdentity(newer)) return older;
        if (isIdentity(older)) return newer;
        return composition.apply(newer, older);
    }

    private T effectiveValue(int node, T carry, long length) {
        T x = nodeValue(node);
        return isIdentity(carry) ? x : mapping.apply(carry, x, length);
    }

    private T childCarry(int node, T carry) {
        return node == NULLPTR ? carry : compose(carry, lazy.get(node));
    }

    private static long midpoint(long lo, long hi) {
        return lo + ((hi - lo) >>> 1);
    }

    private void predicateCheck(Predicate<? super T> f) {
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