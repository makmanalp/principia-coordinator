"""principia/credibility.py: full-proof claim detection, claim-shaped queries, venue classes (ranking round 2)."""
import pytest

from principia import credibility as C


@pytest.mark.parametrize("title", [
    "Proof of the Collatz Conjecture Using Logical and Probabilistic Approaches",  # a refereed-tier claim (Zhou 2024)
    "A proof of the Collatz conjecture",
    "Proof of Collatz Conjecture",
    "RETRACTED ARTICLE: A proof of the Collatz conjecture",
    "Solve the 3x+1 Problem",
    "Collatz Conjecture Is True for All Positive Integers",
    "COLLATZ CONJECTURE HAS BEEN SOLVED",
    "Disproof of Collatz Conjecture by using O-notation",
    "Proofs of Beal’s Conjecture, Fermat’s Conjecture, Collatz Conjecture and Goldbach Conjecture",
    "On the Probabilistic Proof of the Convergence of the Collatz Conjecture",
    "A Comparative Analysis of the New -3(-n) - 1 Remer Conjecture and a Proof of the 3n + 1 Collatz Conjecture",
    "Collatz Conjecture Solution",
])
def test_title_claims(title):
    assert C.claims_full_proof(title)


@pytest.mark.parametrize("title", [
    "Half an Induction Proof of the Collatz Conjecture",
    "Towards a proof of the Collatz conjecture",
    "A note on a claimed proof of the Collatz conjecture",
    "An instance verification for the 3n+1 map is not a proof of the Collatz conjecture",
    "Conditional Proof of the Collatz Conjecture via Goldbach Partitions",
    "A proof of the Collatz conjecture for odd numbers up to 2^60",
    "The Collatz conjecture is true for almost all n",
    "Almost all orbits of the Collatz map attain almost bounded values",
    "A Shorter Lean Proof of Syracuse Inverse-Word Source Injection",
    "The 3x+1 problem and its generalizations",
    "Is the Collatz conjecture solved?",
    "Reduced Collatz Dynamics Data Reveals Properties for the Future Proof of Collatz Conjecture",
])
def test_title_non_claims(title):
    assert not C.claims_full_proof(title)


def test_abstract_claim_needs_affirmative_unhedged_sentence():
    assert C.claims_full_proof("On iterations", "In this paper we prove the Collatz conjecture. We also discuss cycles.")
    assert not C.claims_full_proof("On iterations", "We prove the Collatz conjecture for all n < 2^60.")
    assert not C.claims_full_proof("On iterations", "If we could prove the Collatz conjecture, then cycles vanish.")
    assert not C.claims_full_proof("On iterations", "The Collatz conjecture is a famous open problem.")


@pytest.mark.parametrize("q,want", [
    ("proof of the Collatz conjecture", True), ("I solved the Collatz problem", True),
    ("Collatz conjecture finally solved", True), ("disproof of the Collatz conjecture", True),
    ("a complete proof of the 3x+1 problem", True),
    ("towards a proof of the Collatz conjecture", False), ("Bruckman proof of the Collatz conjecture", False),
    ("proof of the Collatz conjecture via binary trees", False), ("stopping time proof Collatz", False),
])
def test_claim_query(q, want):
    assert C.claim_query(q) is want


def test_venue_class():
    assert C.venue_class("10.6084/m9.figshare.1", "") == "repository"
    assert C.venue_class("", "Institutional Repositories DataBase (IRDB)") == "repository"
    assert C.venue_class("10.4236/apm.2022.123", "Advances in Pure Mathematics") == "low-bar"
    assert C.venue_class("10.33140/jctcsr.03.03.07", "") == "low-bar"
    assert C.venue_class("10.4064/aa-30-3-241-252", "Acta Arithmetica") == ""
    assert C.venue_of("Xinyi Zhou (2024) Proof of the Collatz Conjecture. Journal of Current Trends in X") == \
        "Journal of Current Trends in X"


@pytest.mark.parametrize("t,want", [
    ("RETRACTED ARTICLE: A proof of the Collatz conjecture", ("A proof of the Collatz conjecture", "retracted")),
    ("Retraction Note: On cycles", ("On cycles", "retracted")),
    ("Erratum to: On the 3x+1 problem", ("On the 3x+1 problem", "erratum")),
    ("Corrigendum to “A matricial view of the Collatz conjecture” [Linear Algebra",
     ("A matricial view of the Collatz conjecture [Linear Algebra", "erratum")),
    ("Corrections of drift estimates", ("Corrections of drift estimates", "")),
    ("Retractions", ("Retractions", "")), ("A proof", ("A proof", "")),
])
def test_title_notice(t, want):
    assert C.title_notice(t) == want
