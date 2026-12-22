p288-irreducible (Pandoro288, 22 Dec): census of return-irreducible cycle words + controls.
  python3 -I census.py 18 13        # exhaustive table (S<=18; one-pair test to S<=13), < 1 min
  python3 -I census.py sample S N seed   # random cycle-range words
  python3 -I controls.py            # 3x+5 minima 187/347, 3x-1 minimum 17, reducible controls
