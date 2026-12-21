#!/usr/bin/env python3
"""Independent finite board/edge fixture; never evaluates a game's optimal value."""
import itertools
import math
import chess


def deploy(x, y, white_order=range(8), black_order=range(8)):
    board = chess.Board()
    for a, b in zip(white_order, black_order):
        for file, src, dst in ((a, 1, 3 if x & (1 << a) else 2),
                               (b, 6, 4 if y & (1 << b) else 5)):
            move = chess.Move(chess.square(file, src), chess.square(file, dst))
            assert board.is_legal(move), (x, y, board.fen(), move)
            board.push(move)
    assert board.turn == chess.WHITE
    assert board.castling_xfen() == "KQkq"
    assert board.halfmove_clock == 0
    assert not board.has_legal_en_passant()
    assert board.outcome(claim_draw=False) is None
    return board


boards = {}
for x, y in itertools.product(range(256), repeat=2):
    board = deploy(x, y)
    boards[x, y] = board.board_fen()
assert len(set(boards.values())) == 65536
print("PASS all 65,536 distinct board placements, 16-ply legal histories, White turn, rights and zero clock")
print("PASS no legal en passant or automatic ending detected by python-chess (Lean separately handles dead positions)")

# Exercise both independent orders and both abstract edge directions.
for x, y in itertools.product((0, 1, 85, 170, 255), repeat=2):
    board = deploy(x, y, reversed(range(8)), (2, 5, 1, 7, 0, 6, 3, 4))
    assert board.board_fen() == boards[x, y]
print("PASS 25 order-permutation controls")

sizes = [bin(mask).count("1") for mask in range(256)]
edge_count = 0
majority_count = 0
for (x, y), fen in boards.items():
    b = chess.Board(f"{fen} w KQkq - 0 9")
    deficit = sizes[x] < sizes[y]
    majority_count += not deficit
    for i in range(8):
        if x & (1 << i):
            continue
        other = (y, x | (1 << i))
        assert deficit != (sizes[other[0]] < sizes[other[1]])
        m = chess.Move(chess.square(i, 2), chess.square(i, 3))
        assert b.is_legal(m)
        b.push(m)
        reflected = b.mirror()
        assert reflected.board_fen() == boards[other]
        assert reflected.turn == chess.WHITE and reflected.castling_xfen() == "KQkq"
        assert reflected.halfmove_clock == 0 and not reflected.has_legal_en_passant()
        b.pop()
        edge_count += 1
assert edge_count == 8 * 32768
assert majority_count == (4**8 + math.comb(16, 8)) // 2 == 39203
assert len(boards) - majority_count == 26333
print(f"PASS {edge_count:,} legal pawn-extension/reflection comparisons")
print("PASS abstract extremal assignment B(x,y) iff |x| >= |y| satisfies both transfer implications")
print("PASS abstract ceiling 39,203 and complement 26,333")
print(f"python-chess module version: {chess.__version__}")
