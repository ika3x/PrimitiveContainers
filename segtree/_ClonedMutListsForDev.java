import java.util.*;
import java.util.stream.IntStream;
import java.util.stream.LongStream;

class IntMutList implements Iterable<Integer> {
    private int[] dat;
    private int size;

    public IntMutList() {
        this(8);
    }
    
    public IntMutList(int capacity) {
        dat = new int[capacity];
        size = 0;
    }

    public IntMutList(int[] in) {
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

    public static IntMutList[] makeArray(int length) {
        IntMutList[] res = new IntMutList[length];
        for (int i = 0; i < res.length; i++) res[i] = new IntMutList();
        return res;
    }

    private void grow() {
        int newCap = (dat.length <= 128) ? dat.length << 1 : dat.length + (dat.length >> 1);
        newCap = Math.max(newCap, 8);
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

class LongMutList implements Iterable<Long> {
    private long[] dat;
    private int size;

    public LongMutList() {
        this(8);
    }
    
    public LongMutList(int capacity) {
        dat = new long[capacity];
        size = 0;
    }

    public LongMutList(long[] in) {
        size = in.length;
        dat = new long[size];
        System.arraycopy(in, 0, dat, 0, size);
    }

    public void add(long x) {
        if (size == dat.length) {
            grow();
        }
        dat[size++] = x;
    }

    public void set(int index, long value) {
        checkIndex(index);
        dat[index] = value;
    }

    public long get(int index) {
        checkIndex(index);
        return dat[index];
    }

    public long getFirst() {
        return get(0);
    }
    
    public long getLast() {
        return get(size-1);
    }

    public long pollLast() {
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

    public int binarySearch(long target) {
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
        newCap = Math.max(newCap, 8);
        long[] newData = new long[newCap];
        System.arraycopy(dat, 0, newData, 0, size);
        dat = newData;
    }

    public long[] toArray() {
        long[] res = new long[size];
        System.arraycopy(dat, 0, res, 0, size);
        return res;
    }

    public static LongMutList[] makeArray(int length) {
        LongMutList[] res = new LongMutList[length];
        for (int i = 0; i < res.length; i++) res[i] = new LongMutList();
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
        StringBuilder sb = new StringBuilder(Long.toString(dat[0]));
        for (int i = 1; i < size; i++) {
            sb.append(' ').append(dat[i]);
        }

        return sb.toString();
    }

    @Override
    public PrimitiveIterator.OfLong iterator() {
        return new PrimitiveIterator.OfLong() {
            private int cursor = 0;
            @Override
            public boolean hasNext() { return cursor < size; }
            @Override
            public long nextLong() {
                if (cursor >= size) throw new NoSuchElementException();
                return dat[cursor++];
            }
        };
    }

    public LongStream stream() {
        return Arrays.stream(dat, 0, size);
    }
}
