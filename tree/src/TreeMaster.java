import java.util.*;
import java.util.stream.IntStream;

class TreeMaster {
    private static final int DEFAULT_CAPACITY = 8;

    private static class IntMutList implements Iterable<Integer> {
        private int[] dat;
        private int size;
    
        private IntMutList() {
            this(DEFAULT_CAPACITY);
        }
        
        private IntMutList(int capacity) {
            dat = new int[capacity];
            size = 0;
        }
    
        private IntMutList(int[] in) {
            size = in.length;
            dat = new int[size];
            System.arraycopy(in, 0, dat, 0, size);
        }
    
        public void add(int x) {
            if (size == dat.length) {
                grow();
            }
            dat[size++] = x;
        }
    
        public void set(int index, int value) {
            checkIndex(index);
            dat[index] = value;
        }
    
        public int get(int index) {
            checkIndex(index);
            return dat[index];
        }
    
        public int getFirst() {
            return get(0);
        }
        
        public int getLast() {
            return get(size-1);
        }
    
        public int pollLast() {
            if (size == 0) {throw new NoSuchElementException();}
            return dat[--size];
        }
    
        public void removeLast() {
            pollLast();
        }
    
        public void clear() {
            size = 0;
        }
    
        public void sort() {
            Arrays.sort(dat, 0, size);
        }
    
        public int binarySearch(int target) {
            int left = 0;
            int right = size-1;
            while (left <= right) {
                int mid = left + ((right - left) >> 1);
                if (dat[mid] == target) {return mid;}
    
                if (dat[mid] > target) {
                    right = mid - 1;
                } else {
                    left = mid + 1;
                }
            }
            return ~left;
        }
    
        private void checkIndex(int index) {
            if (index < 0 || index >= size) {
                throw new ArrayIndexOutOfBoundsException("Index " + index + " out of bounds for size " + size);
            }
        }
    
        public int size() {
            return size;
        }
    
        public boolean isEmpty() {
            return size == 0;
        }
    
        private void grow() {
            int newCap = (dat.length <= 128) ? dat.length << 1 : dat.length + (dat.length >> 1);
            newCap = Math.max(newCap, DEFAULT_CAPACITY);
            int[] newData = new int[newCap];
            System.arraycopy(dat, 0, newData, 0, size);
            dat = newData;
        }
    
        public int[] toArray() {
            int[] res = new int[size];
            System.arraycopy(dat, 0, res, 0, size);
            return res;
        }
    
        @Override
        public String toString() {
            if (size == 0) {return "[]";}
            StringBuilder sb = new StringBuilder("[");
            sb.append(dat[0]);
            for (int i = 1; i < size; i++) {
                sb.append(',').append(' ').append(dat[i]);
            }
            sb.append(']');
    
            return sb.toString();
        }
    
        public String toCPString() {
            if (size == 0) {return "";}
            StringBuilder sb = new StringBuilder(Integer.toString(dat[0]));
            for (int i = 1; i < size; i++) {
                sb.append(' ').append(dat[i]);
            }
    
            return sb.toString();
        }
    
        @Override
        public PrimitiveIterator.OfInt iterator() {
            return new PrimitiveIterator.OfInt() {
                private int cursor = 0;
                @Override
                public boolean hasNext() { return cursor < size; }
                @Override
                public int nextInt() {
                    if (cursor >= size) throw new NoSuchElementException();
                    return dat[cursor++];
                }
            };
        }
    
        public IntStream stream() {
            return Arrays.stream(dat, 0, size);
        }
    }
    
    
    private int[] top, etArr, etBackArr, sz, pos, inv;
    private final int[] p1;
    private final int[] depArr;
    private final int V, R;

    private final IntMutList[] G;
    private IntMutList dfsOrder = new IntMutList();
    private int[] dfsOrderBack;
    private int[][] g2;
    
    public TreeMaster(int n, int root) {
        this.V = n;
        int K = 1;
        this.G = new IntMutList[V];
        for (int i = 0; i < V; i++) { G[i] = new IntMutList(4); }
        this.R = root;
        
        while ((1 << K) < V) K++;

        p1 = new int[V];
        Arrays.fill(p1, -1);
        depArr = new int[V];
    }

    public void addEdge(int u, int v) { G[u].add(v); G[v].add(u); }

    // assert: the graph is a tree
    public int[][] buildMain() {
        g2 = new int[V][];
        for (int i = 0; i < V; i++) {
            g2[i] = G[i].toArray();
        }

        dfs();

        return g2;
    }

    private void dfs() {
        Arrays.fill(depArr, -1);

        IntMutList stack = new IntMutList();

        p1[R] = -1;
        depArr[R] = 0;

        stack.add(R);

        while (!stack.isEmpty()) {
            int c = stack.pollLast();
            dfsOrder.add(c);
            for (int k : g2[c]) {
                if (depArr[k] != -1) { continue; }
                
                depArr[k] = depArr[c] + 1;
                p1[k] = c;

                stack.add(k);
            }
        }
    }

    public void buildHld() {
        sz = new int[V];
        int[] heavy = new int[V];
        Arrays.fill(heavy, -1);

        for (int i = V - 1; i >= 0; i--) {
            int v = dfsOrder.get(i);
            sz[v]++;
            int p = p1[v];
            if (p >= 0) {
                sz[p] += sz[v];
                if (heavy[p] == -1 || sz[v] > sz[heavy[p]]) heavy[p] = v;
            }
        }

        pos = new int[V];
        inv = new int[V];
        IntMutList stack = new IntMutList();
        stack.add(R);
        top = new int[V];
        top[R] = R;
        int cur = 0;

        while (!stack.isEmpty()) {
            int v = stack.pollLast();
            pos[v] = cur;
            inv[cur++] = v;

            int h = heavy[v];
            for (int k : g2[v]) {
                if (k == p1[v] || k == h) continue;
                top[k] = k;
                stack.add(k);
            }
            if (h != -1) {
                top[h] = top[v];
                stack.add(h);
            }
        }
    }

    public int lca(int a, int b) {
        while (top[a] != top[b]) {
            if (depArr[top[a]] > depArr[top[b]]) { a = p1[top[a]]; }
            else { b = p1[top[b]]; }
        }
        return depArr[a] < depArr[b] ? a : b;
    }

    public int getDfsOrder(int i) {
        return dfsOrder.get(i);
    }

    public int backDfsOrder(int v) {
        if (dfsOrderBack == null) {
            dfsOrderBack = new int[V];
            for (int i = 0; i < V; i++) {
                dfsOrderBack[dfsOrder.get(i)] = i;
            }
        }

        return dfsOrderBack[v];
    }

    public void buildEulerTour() {
        IntMutList stack = new IntMutList();
        etArr = new int[2 * V];
        etBackArr = new int[2 * V];

        int index = 0;

        stack.add(R);
        /*
            et[index] = at;
            back[at] = index++;
            for (int v : g[at]) {
                if (v != par) dfs(v);
            }
            et[index] = at;
            back[at + N] = index++;

            (reverse order)
        */

        while (!stack.isEmpty()) {
            int c = stack.pollLast();
            if (c < 0) {
                c = ~c;
                etArr[index] = c;
                etBackArr[c + V] = index++;
                continue;
            }

            etArr[index] = c;
            etBackArr[c] = index++;
            stack.add(~c);

            for (int k : g2[c]) {
                if (k != parent(c)) stack.add(k);
            }
        }
    }

    public int etBack(int i) {
        if (i < 0) i = (~i) + V;
        return etBackArr[i];
    }

    public int etGet(int t) {
        return etArr[t];
    }

    public int[] fromLeavesToRoot() {
        IntMutList[] buckets = new IntMutList[V];
        for (int i = 0; i < V; i++) buckets[i] = new IntMutList(4);

        for (int i = 0; i < V; i++) {
            buckets[depArr[i]].add(i);
        }

        IntMutList res = new IntMutList(V);

        for (int i = V-1; i >= 0; i--) {
            buckets[i].stream().forEach(res::add);
        }
        
        return res.toArray();
    }

    public int[] fromRootToLeaves() {
        IntMutList[] buckets = new IntMutList[V];
        for (int i = 0; i < V; i++) buckets[i] = new IntMutList(4);

        for (int i = 0; i < V; i++) {
            buckets[depArr[i]].add(i);
        }

        IntMutList res = new IntMutList(V);

        for (int i = 0; i < V; i++) {
            buckets[i].stream().forEach(res::add);
        }
        
        return res.toArray();
    }

    public int compareDepth(int u, int v) {
        return Integer.compare(depArr[u], depArr[v]);
    }
    
    public int parent(final int v) {
        return p1[v];
    }

    public int parent(int v, int k) {
        if (k < 0 || k > depArr[v]) return -1;
        while (true) {
            int t = top[v];
            int d = depArr[v] - depArr[t];
            if (k <= d) return inv[pos[v] - k];
            k -= d + 1;
            v = p1[t];
        }
    }

    public int distance(int u, int v) {
        int l = lca(u, v);
        return depArr[u] + depArr[v] - 2 * depArr[l];
    }

    public int depth(int v) {
        return depArr[v];
    }
}