(import Cute.Data.Integer open)
(namespace Mine
  (def seven () ℕ (open ℕ (◌+◌ 3 4))))
(def eight ((n : ℕ)) ℕ by
  (<= () (open Mine)
    (() (suc seven))))
(normal (eight 0))
(open Mine)
(normal seven)
