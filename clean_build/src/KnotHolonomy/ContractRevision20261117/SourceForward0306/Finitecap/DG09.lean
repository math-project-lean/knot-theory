import DG09965RegularFiniteRoute
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open DG09965
/-- Equal-dimensional C1 determinant certificate for precisely the original
2D and 4D coordinate problems. All entries are constructed below, not input
Sard/transversality hypotheses. -/
structure DG09Data : Prop where
  critical2 (f : Coord 2 → Coord 2) (U : Set (Coord 2))
      (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) : volume (f '' criticalSet f U) = 0
  regular2 (m : ℕ) (f : Fin m → Coord 2 → Coord 2) (U : Fin m → Set (Coord 2))
      (hU : ∀j, IsOpen (U j)) (hf : ∀j, ContDiffOn ℝ 1 (f j) (U j))
      (c : Coord 2) (ε : ℝ) (hε : 0<ε) :
      ∃y∈Metric.ball c ε, ∀j x, x∈U j → f j x=y → Function.Bijective (fderiv ℝ (f j) x)
  flatten2 (A : Coord 2 →L[ℝ] Coord 2) (hA : A.det=0) (m : ℝ≥0) (hm : 0<m) :
      ∀ᶠ δ : ℝ≥0 in 𝓝[Set.Ioi 0] 0, ∀ (s : Set (Coord 2)) (f : Coord 2 → Coord 2),
        ApproximatesLinearOn f A s δ → volume (f '' s) ≤ (m:ℝ≥0∞) * volume s
  critical4 (f : Coord 4 → Coord 4) (U : Set (Coord 4))
      (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) : volume (f '' criticalSet f U) = 0
  regular4 (m : ℕ) (f : Fin m → Coord 4 → Coord 4) (U : Fin m → Set (Coord 4))
      (hU : ∀j, IsOpen (U j)) (hf : ∀j, ContDiffOn ℝ 1 (f j) (U j))
      (c : Coord 4) (ε : ℝ) (hε : 0<ε) :
      ∃y∈Metric.ball c ε, ∀j x, x∈U j → f j x=y → Function.Bijective (fderiv ℝ (f j) x)
  flatten4 (A : Coord 4 →L[ℝ] Coord 4) (hA : A.det=0) (m : ℝ≥0) (hm : 0<m) :
      ∀ᶠ δ : ℝ≥0 in 𝓝[Set.Ioi 0] 0, ∀ (s : Set (Coord 4)) (f : Coord 4 → Coord 4),
        ApproximatesLinearOn f A s δ → volume (f '' s) ≤ (m:ℝ≥0∞) * volume s
  compactFinite2 (f:Coord 2→Coord 2) (U K:Set (Coord 2))
      (hU:IsOpen U) (hf:ContDiffOn ℝ 1 f U) (hK:IsCompact K)
      (hKU:K⊆U) (hz:∀x∈K,(fderiv ℝ f x).det=0) (m:ℝ≥0) (hm:0<m) :
      volume (f '' K) ≤ (m:ℝ≥0∞)*volume K
  compactFinite4 (f:Coord 4→Coord 4) (U K:Set (Coord 4))
      (hU:IsOpen U) (hf:ContDiffOn ℝ 1 f U) (hK:IsCompact K)
      (hKU:K⊆U) (hz:∀x∈K,(fderiv ℝ f x).det=0) (m:ℝ≥0) (hm:0<m) :
      volume (f '' K) ≤ (m:ℝ≥0∞)*volume K
  compactNull2 (f:Coord 2→Coord 2) (U K:Set (Coord 2))
      (hU:IsOpen U) (hf:ContDiffOn ℝ 1 f U) (hK:IsCompact K)
      (hKU:K⊆U) (hz:∀x∈K,(fderiv ℝ f x).det=0) : volume (f '' K)=0
  compactNull4 (f:Coord 4→Coord 4) (U K:Set (Coord 4))
      (hU:IsOpen U) (hf:ContDiffOn ℝ 1 f U) (hK:IsCompact K)
      (hKU:K⊆U) (hz:∀x∈K,(fderiv ℝ f x).det=0) : volume (f '' K)=0
namespace DG09
theorem actual : DG09Data where
  compactNull2 := compact_finite_critical_null
  compactNull4 := compact_finite_critical_null
  compactFinite2 := compact_finite_critical_bound
  compactFinite4 := compact_finite_critical_bound
  critical2 := open_critical_null_finite_route
  regular2 := fun _ => finite_regular_finite_route
  flatten2 := singular_flattening
  critical4 := open_critical_null_finite_route
  regular4 := fun _ => finite_regular_finite_route
  flatten4 := singular_flattening
end DG09
end KnotHolonomy.ContractRevision20261117.SourceForward0306
