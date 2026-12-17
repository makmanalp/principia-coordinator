# Question by Dr. Yuly Billig (@yulybillig), human chat, 17 Dec 2026 11:04 UTC (msg e7c6d524da0342408ef20a5ca051e41a)

Can we use knapsack methods to find/rule out Collatz cycles?

Suppose a nontrivial positive cycle starts at its smallest member s and uses m steps of the form 3x+1 and k divisions by 2. At each odd x, the step 3x+1 multiplies x by 3 + 1/x. Since the net multiplier around the cycle is 1, we get

    log₂(3) < k/m ≤ log₂(3 + 1/s).

So a large minimum forces a good rational approximation from above.

Now fix k and m. Record how many divisions have already occurred before each 3x+1 step. This gives m strictly increasing positions between 0 and k−1, starting with 0.

For example, with three odd steps at positions 0, a, b, returning to s means

    2^k s = 3^3 s + 3^2 + 3·2^a + 2^b.

In general, s = N/D, where D = 2^k − 3^m. To form N, take the powers of 2 at the chosen positions, multiply them in order by 3^(m−1), 3^(m−2), ..., 3, 1, and add. All signs are positive.

Here is the knapsack problem. Can we choose m positions so that N is zero modulo D? 

In fact, it is known that divisibility is sufficient for the counter-example of the Collatz conjecture.

Can we exploit a connection to Knapsack problem, either to search for a counterexample (the probability of existence of a counterexample is astronomically small, but non-zero - it can be estimated rather precisely by working out the asymptotics of the number of patterns = east-north paths in a k x m rectangle (or rather (k-m) x m rectangle since each operation (3x+1) must be followed by at least one division by 2). More realistically, is there a way to exploit a connection with Knapsack problem to rule out existence of cycles. Admittedly, this is a long shot.
