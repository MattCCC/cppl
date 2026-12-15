// A reflexive observation does not establish that the map contains its key.
law unchecked(@Map<int, int> m, int key)
    proves (at(m, key) == at(m, key));
int main() { return 0; }
