import Main.WangZahl
import Main.TubeGeometry
import Main.Covering
import Main.Dimensions

open MeasureTheory Metric Filter
open scoped NNReal ENNReal Topology

-- Use a concrete positive exponent in the Wang–Zahl lower bound.
example : ∃ η d : ℝ, 0 < η ∧ 0 < d ∧ ∀ δ A : ℝ,
    0 < δ → δ ≤ d → Kakeya.WZTwistedArea δ η A → δ ^ (1 / 2 : ℝ) ≤ A :=
  Kakeya.wz_twisted_area_lower (1 / 2) (by norm_num)

-- Use exponent 2 for the small ball cover inequality.
example (K : Set (EuclideanSpace ℝ (Fin 3))) (h : Kakeya.IsBesicovitch K) :
    ∃ R : ℝ, 0 < R ∧ ∀ (n : ℕ) (c : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ),
      (∀ i, 0 < r i ∧ r i ≤ R) → K ⊆ ⋃ i, ball (c i) (r i) →
      1 ≤ ∑ i, (r i) ^ (2 : ℝ) :=
  Kakeya.IsBesicovitch.ball_cover_cost K h 2 (by norm_num) (by norm_num)

-- Pull the conclusions out independently, without assuming the other antecedent.
example (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧
    ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ (F : Finset (Set (EuclideanSpace ℝ (Fin 3))))
        (Y : Set (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
        (P : ℝ → Finset (Set (EuclideanSpace ℝ (Fin 3)))),
        Kakeya.UniformLebesgueTubes A δ F Y P → δ ^ η ≤ Kakeya.shadingDensity F Y →
        (Kakeya.FrostmanEveryScale δ (δ ^ (-η)) F P →
          δ ^ ε ≤ volume.real (Kakeya.shadedUnion F Y)) ∧
        ((∀ ρ ∈ Set.Icc δ 1, Kakeya.maxDensity (P ρ) ≤ δ ^ (-η)) →
          Kakeya.multiplicity F Y ≤ δ ^ (-ε)) := by
  obtain ⟨η, d, hη, hd, est⟩ := Kakeya.sticky_shared_parameters A hA ε hε
  refine ⟨η, d, hη, hd, ?_⟩
  intro δ hδ hsmall F Y P hu hdense
  constructor
  · intro hf
    exact (est δ hδ hsmall F Y P hu hdense).1 hf
  · intro hk
    exact (est δ hδ hsmall F Y P hu hdense).2 hk

-- Consume the combined dimension result using only compactness and unit segments.
example (K : Set (EuclideanSpace ℝ (Fin 3))) (hc : IsCompact K)
    (hs : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 →
      ∃ x : EuclideanSpace ℝ (Fin 3), ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • v ∈ K) :
    dimH K = 3 ∧ Kakeya.lowerMinkowskiDim K = Kakeya.upperMinkowskiDim K ∧
    Tendsto (fun r : ℝ≥0 => ENNReal.ofReal
      (Real.log ((Metric.coveringNumber r K).toNat : ℝ) / (-Real.log (r : ℝ))))
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (3 : ℝ≥0∞)) := by
  obtain ⟨h, l, u, t⟩ := Kakeya.IsBesicovitch.dimensions_eq_three K ⟨hc, hs⟩
  exact ⟨h, l.trans u.symm, t⟩
