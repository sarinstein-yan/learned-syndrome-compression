src/certify.so: src/certify.c
	$(CC) -O3 -std=c11 -Wall -Wextra -fPIC -shared $< -o $@
