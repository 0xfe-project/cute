(import Cute.Data.Nat open)
(def twice ((n : ℕ)) ℕ (ℕ.◌+◌ n n))
(normal (twice 3))

(def swapped () (-> (sigma (_ : ℕ) ℕ) (sigma (_ : ℕ) ℕ)) by (((pair a b)) (pair b a)))

(def before ((n : ℕ)) ℕ by (<= () (elim n) (((bar zero)) zero) (((bar (suc m))) m)))
(normal (before 3))

(def counted ((n : ℕ)) ℕ (where (def up () (-> ℕ ℕ) by ((zero) zero) (((suc m)) (suc (suc (up m))))) (up n)))
(normal (counted 3))

(def pairing ((left : ℕ) (right : ℕ)) (sigma (_ : ℕ) ℕ) (pair left right))
(def next-to ((n : ℕ)) (sigma (_ : ℕ) ℕ) by (<= () (apply pairing) (left (() n)) (right (() (suc n)))))
(normal (next-to 1))

(def Box () (Type (+ ℓ 1)) (-> ℕ (Type ℓ)))
(def First ((b : (Box (max ℓ ℓ')))) (Type (max ℓ ℓ')) (b 0))
(def small () (Box 0) (fn (n) ℕ))
(refuse (def large () (Box 1 ℓ) small))
