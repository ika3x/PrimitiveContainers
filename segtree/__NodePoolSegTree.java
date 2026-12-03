import java.util.ArrayList;
import java.util.function.*;

/**
 * @verified https://atcoder.jp/contests/practice2/tasks/practice2_j
 */
class __NodePoolSegTree<S> {
    @FunctionalInterface 
    public interface MergeOperator<S> {
        void apply(S a, S b, S m);    
    }

    final int MAX;

    final int N;
    final MergeOperator<S> op;
    final Supplier<S> nodeGenerator;
    final Consumer<S> eTransformer;
    final S E;

    final ArrayList<S> nodePool = new ArrayList<>();

    final S[] data;

    @SuppressWarnings("unchecked")
    public __NodePoolSegTree(int n, MergeOperator<S> op, Supplier<S> gen, Consumer<S> et) {
        this.MAX = n;
        int k = 1;
        while (k < n) k <<= 1;
        this.N = k;
        this.op = op;
        this.nodeGenerator = gen;
        this.eTransformer = et;
        this.data = (S[]) new Object[N << 1];
        for (int i = 0; i < N; i++) {
            data[i] = nodeGenerator.get();
            eTransformer.accept(data[i]);
        }

        this.E = nodeGenerator.get();
        eTransformer.accept(this.E);
    }

    public __NodePoolSegTree(S[] dat, MergeOperator<S> op, Supplier<S> gen, Consumer<S> et) {
        this(dat.length, op, gen, et);
        build(dat);
    }

    private void build(S[] dat) {
        S freeNode = nodeGenerator.get();
        for (int i = 0; i < MAX; i++) {
            S node = data[i + N];
            op.apply(node, dat[i], freeNode);
            freeNode = node;
        }

        for (int i = N - 1; i > 0; i--) {
            op.apply(data[i << 1 | 0], data[i << 1 | 1], data[i]);
        }
    }

    public S withdraw() {
        return nodePool.isEmpty() ? nodeGenerator.get() : nodePool.removeLast();
    }

    public S withdrawAsE() {
        S node = withdraw();
        eTransformer.accept(node);
        return node;
    }

    public void deposit(S x) {
        nodePool.add(x);
    }

    public void set(int p, S x) {
        exclusiveRangeCheck(p);
        deposit(data[p += N]);
        data[p] = x;
        p >>= 1;
        while (p > 0) {
            op.apply(data[p << 1 | 0], data[p << 1 | 1], data[p]);
            p >>= 1;
        }
    }

    public S get(int p) {
        exclusiveRangeCheck(p);
        return data[p + N];
    }

    public S getCopied(int p) {
        exclusiveRangeCheck(p);
        S node = withdrawAsE();
        op.apply(data[p + N], E, node);
        return node;
    }

    public S prod(int l, int r) {
        if (l > r) {
            throw new IllegalArgumentException(
                String.format("Invalid range: [%d, %d)", l, r)
            );
        }
        inclusiveRangeCheck(l);
        inclusiveRangeCheck(r);

        S sumLeft = withdrawAsE();
        S sumRight = withdrawAsE();
        S temp = withdraw();
        l += N; r += N;

        while (l < r) {
            if ((l & 1) == 1) {
                op.apply(sumLeft, data[l++], temp);
                S t = sumLeft;
                sumLeft = temp;
                temp = t;
            }
            if ((r & 1) == 1) {
                op.apply(data[--r], sumRight, temp);
                S t = sumRight;
                sumRight = temp;
                temp = t;
            }
            l >>= 1; r >>= 1;
        }
        
        op.apply(sumLeft, sumRight, temp);

        deposit(sumLeft);
        deposit(sumRight);

        return temp;
    }

    public S allProd() {
        return data[1];
    }

    public S allProdCopied() {
        S node = withdraw();
        op.apply(data[1], E, node);
        return node;
    }

    public int maxRight(int l, java.util.function.Predicate<S> f) {
        inclusiveRangeCheck(l);
        if (!f.test(E)) {
            throw new IllegalArgumentException("Identity element must satisfy the condition.");
        }
        if (l == MAX) return MAX;
        l += N;
        S sum = withdrawAsE();

        S temp = withdraw();

        do {
            l >>= Integer.numberOfTrailingZeros(l);
            op.apply(sum, data[l], temp);
            if (!f.test(temp)) {
                while (l < N) {
                    l = l << 1;
                    op.apply(sum, data[l], temp);
                    if (f.test(temp)) {
                        S t = sum;
                        sum = temp;
                        temp = t;
                        l++;
                    }
                }
                return l - N;
            }

            S t = sum;
            sum = temp;
            temp = t;

            l++;
        } while ((l & -l) != l);
        return MAX;
    }

    public int minLeft(int r, java.util.function.Predicate<S> f) {
        inclusiveRangeCheck(r);
        if (!f.test(E)) {
            throw new IllegalArgumentException("Identity element must satisfy the condition.");
        }
        if (r == 0) return 0;
        r += N;
        S sum = withdrawAsE();
        S temp = withdraw();

        do {
            r--;
            while (r > 1 && (r & 1) == 1) r >>= 1;
            op.apply(data[r], sum, temp);
            if (!f.test(temp)) {
                while (r < N) {
                    r = r << 1 | 1;

                    op.apply(data[r], sum, temp);
                    if (f.test(temp)) {
                        S t = sum;
                        sum = temp;
                        temp = t;
                        
                        r--;
                    }
                }
                return r + 1 - N;
            }
            S t = sum;
            sum = temp;
            temp = t;
        } while ((r & -r) != r);
        return 0;
    }

    private void exclusiveRangeCheck(int p) {
        if (p < 0 || p >= MAX) {
            throw new IndexOutOfBoundsException(
                String.format("Index %d out of bounds for the range [%d, %d).", p, 0, MAX)
            );
        }
    }

    private void inclusiveRangeCheck(int p) {
        if (p < 0 || p > MAX) {
            throw new IndexOutOfBoundsException(
                String.format("Index %d out of bounds for the range [%d, %d].", p, 0, MAX)
            );
        }
    }

    // **************** DEBUG **************** //

    private int indent = 6;

    public void setIndent(int newIndent) {
        this.indent = newIndent;
    }

    @Override
    public String toString() {
        return toSimpleString();
    }

    public String toDetailedString() {
        return toDetailedString(1, 0);
    }

    private String toDetailedString(int k, int sp) {
        if (k >= N) return indent(sp) + data[k];
        String s = "";
        s += toDetailedString(k << 1 | 1, sp + indent);
        s += "\n";
        s += indent(sp) + data[k];
        s += "\n";
        s += toDetailedString(k << 1 | 0, sp + indent);
        return s;
    }

    private static String indent(int n) {
        StringBuilder sb = new StringBuilder();
        while (n --> 0) sb.append(' ');
        return sb.toString();
    }

    public String toSimpleString() {
        StringBuilder sb = new StringBuilder();
        sb.append('[');
        for (int i = 0; i < N; i++) {
            sb.append(data[i + N]);
            if (i < N - 1) sb.append(',').append(' ');
        }
        sb.append(']');
        return sb.toString();
    }
}