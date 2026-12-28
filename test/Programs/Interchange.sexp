(import Cute.Data.Nat open)
(def twice ((n : ℕ)) ℕ (ℕ.◌+◌ n n))
(normal (twice 3))

(def swapped ((p : (sigma (_ : ℕ) ℕ))) (sigma (_ : ℕ) ℕ) (match p (((pair a b)) (pair b a))))

(def before ((n : ℕ)) ℕ by (<= () (elim n) (((bar zero)) zero) (((bar (suc m))) m)))
(normal (before 3))

(def counted ((n : ℕ)) ℕ (where (def up () (-> ℕ ℕ) by ((zero) zero) (((suc m)) (suc (suc (up m))))) (up n)))
(normal (counted 3))

(def pairing ((left : ℕ) (right : ℕ)) (sigma (_ : ℕ) ℕ) (pair left right))
(def next-to ((n : ℕ)) (sigma (_ : ℕ) ℕ) by (<= () (apply pairing) (left (() n)) (right (() (suc n)))))
(normal (next-to 1))
