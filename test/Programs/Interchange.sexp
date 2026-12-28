(import Cute.Data.Nat open)
(def twice ((n : ℕ)) ℕ (ℕ.◌+◌ n n))
(normal (twice 3))

(def swapped ((p : (sigma (_ : ℕ) ℕ))) (sigma (_ : ℕ) ℕ) (match p (((pair a b)) (pair b a))))

(def before ((n : ℕ)) ℕ by (<= () (elim n) (((bar zero)) zero) (((bar (suc m))) m)))
(normal (before 3))
