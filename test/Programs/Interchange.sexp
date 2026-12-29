(import Cute.Data.Nat open)
(def twice ((n : ℕ)) ℕ (ℕ.◌+◌ n n))
(normal (twice 3))

(def swapped () (-> (sigma (_ : ℕ) ℕ) (sigma (_ : ℕ) ℕ)) by (((pair a b)) (pair b a)))

(def before ((n : ℕ)) ℕ by (<= () (elim n) (((bar zero)) zero) (((bar (suc m))) m)))
(normal (before 3))

(def counted ((n : ℕ)) ℕ (where (def up () (-> ℕ ℕ) by (<= (m) (elim m) ((zero) zero) (((suc m)) (suc (suc (up m)))))) (up n)))
(normal (counted 3))

(def pairing ((left : ℕ) (right : ℕ)) (sigma (_ : ℕ) ℕ) (pair left right))
(def next-to ((n : ℕ)) (sigma (_ : ℕ) ℕ) by (<= () (apply pairing) (left (() n)) (right (() (suc n)))))
(normal (next-to 1))

(def Box () (Type (+ ℓ 1)) (-> ℕ (Type ℓ)))
(def First ((b : (Box (max ℓ ℓ')))) (Type (max ℓ ℓ')) (b 0))
(def small () (Box 0) (fn (n) ℕ))
(refuse (def large () (Box 1 ℓ) small))

(def helped ((n : ℕ)) ℕ by
  (<= () (having (def more ((m : ℕ)) ℕ (suc (suc m))))
    (<= () (elim n) (((bar zero)) (more 0)) (((bar (suc m))) (more m)))))
(record Point () () 0 (x ℕ) (y ℕ))
(record Carrier (ℓ) () (+ ℓ 1) (E (Type ℓ)) (unit E))
(def origin () Point by (<= () split ((.x) 0) ((.y) (helped 3))))
(def height ((p : Point)) ℕ (field y p))
(normal (height origin))
(record Marked (ℓ) () (+ ℓ 1) (include (Carrier ℓ) ((unit one)) whole) (mark E))
(def marked () (Marked 0) by (<= () split ((.E) ℕ) ((.one) 1) ((.mark) 2)))
(def fixed () (with (Carrier 0) (E ℕ)) (field whole marked))
(normal (field unit fixed))

(def smaller () (-> ℕ ℕ ℕ) by (<= (m n) (elim m n) ((zero n) zero) (((suc k) zero) zero) (((suc k) (suc l)) (suc (smaller k l)))))
(normal (smaller 3 5))

(def least ((e : (pi {P : (-> ℕ (Type 0))} (pi (a : (P 0)) (pi (n : ℕ) (P n))))) (k : ℕ)) (sigma (m : ℕ) (path m 0)) by
  (<= () (apply (e k) in p) (a (() (pair k p)))))

(def induct ({P : (-> ℕ (Type 0))} (z : (P 0)) (s : (pi (n : ℕ) (-> (P n) (P (suc n)))))) (pi (n : ℕ) (P n)) by
  (<= (n) (elim n) ((zero) z) (((suc n)) (s n (induct z s n)))))
(def doubled () (-> ℕ ℕ) by (<= (n) (apply (induct n)) ((zero) 0) (((suc n) (bar h)) (suc (suc h)))))
(normal (doubled 4))
