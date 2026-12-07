import OeisA234963.Checker

/-! Sanity checks: the checker must REFUSE to certify numbers that are prime, and wrong data. -/

namespace OeisA234963

-- the binomial coefficient loop, across the 64-step boundary
example : cb 0 = 1 ∧ cb 1 = 2 ∧ cb 10 = 184756 ∧ cb 63 = 6034934435761406706427864636568328000 ∧
    cb 64 = 23951146041928082866135587776380551750 ∧ cb 65 = 95067625827960698145584333020095113100 ∧
    cb 200 = 102952500135414432972975880320401986757210925381077648234849059575923332372651958598336595518976492951564048597506774120 := by
  decide +kernel

-- C(2N, N) - 1 is prime for N = 2, 3, 5, 9, 15, 29 (5, 19, 251, 48619, 155117519, ...):
-- the Fermat test must not certify them
example : fermat1 12 2 1 = false ∧ fermat1 12 3 1 = false ∧ fermat1 12 5 1 = false ∧ fermat1 12 9 2 = false ∧ fermat1 12 15 3 = false ∧ fermat1 12 29 5 = false := by
  decide +kernel
-- nor can a "factor": not 1, not the number itself, not a non-divisor
example : facRun [(2, 5)] 0 1 = false ∧ facRun [(2, 1)] 0 1 = false ∧ facRun [(3, 19)] 0 1 = false ∧
    facRun [(3, 3)] 0 1 = false ∧ facRun [(15, 155117519)] 0 1 = false := by
  decide +kernel
-- C(738, 369) - 1 is a probable prime with 733 bits: refused
example : fermat1 12 369 62 = false := by decide +kernel

-- composites: 69 = 3 · 23, 923 = 13 · 71, 3431 = 47 · 73, 12869 = 17 · 757
example : fermat1 12 4 1 = true ∧ fermat1 12 6 1 = true ∧ fermat1 12 7 1 = true ∧ fermat1 12 8 2 = true ∧ fermat1 12 10 2 = true ∧ fermat1 12 31 5 = true ∧ fermat1 12 33 6 = true := by
  decide +kernel
example : facRun [(4, 3), (6, 13), (7, 47), (8, 757)] 0 1 = true ∧ facRun [(4, 23)] 0 1 = true := by
  decide +kernel
-- a list out of order, a wrong factor in the middle, the number itself: refused
example : facRun [(6, 13), (4, 3)] 0 1 = false ∧ facRun [(4, 3), (6, 11), (7, 47)] 0 1 = false ∧
    facRun [(4, 69)] 0 1 = false := by
  decide +kernel
-- too few digits for the exponent: refused, although the number is composite
example : fermat1 12 33 5 = false ∧ fermat1 12 33 9 = true := by decide +kernel

-- a test in pieces, N = 33 (6 digits), cut at digits 4 and 2
example : fermatFirst 12 33 6 4 4898283113305828606 = true ∧
    fermatMid 12 33 4 2 4898283113305828606
      7098418124938262215 = true ∧
    fermatLast 12 33 2 7098418124938262215 = true := by
  decide +kernel
-- wrong residues, or cuts in the wrong order: refused
example : fermatFirst 12 33 6 4 4898283113305828607 = false ∧
    fermatMid 12 33 4 2 4898283113305828606
      7098418124938262214 = false ∧
    fermatMid 12 33 2 4 4898283113305828606
      7098418124938262215 = false ∧
    fermatFirst 12 33 5 4 4898283113305828606 = false := by
  decide +kernel
-- the prime at N = 29 in pieces: the pieces are fine, the last one is refused
example : fermatFirst 12 29 5 3 9527518160734751 = true ∧
    fermatLast 12 29 3 9527518160734751 = false := by
  decide +kernel

-- trial division: 28111 is prime, 28113 = 3 · 9371
example : trialPrime 28111 = true ∧ trialPrime 28113 = false ∧ trialPrime 1 = false := by decide +kernel

end OeisA234963
