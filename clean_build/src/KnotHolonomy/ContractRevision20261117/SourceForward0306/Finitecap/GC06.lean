import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06StrongOpenBall
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06CompactMinActual
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06OrdinaryHessian
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06LeavingCost
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open GC03 GC04 GC05 GC06
structure GC06Data {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
    (B : GC05Data D) : Prop where
  radial_gauss : ∀ p v w : Coord m, (p,(D.time/2)⁻¹ • v) ∈ Metric.thickening D.radius (phaseZero K) →
    let E := normalizedExp D p (D.time/2)
    matrixPair (g (E v)) (radialVelocity D p v) (fderiv ℝ E v w) = matrixPair (g p) v w
  distance_smooth_minimum : ∃ δ > 0,
    ContDiffOn ℝ ∞ (fun u : Phase m => (intrinsicBoxDistance g O u.1 u.2)^2) {u | u.1 ∈ K ∧ dist u.2 u.1 < δ} ∧
    ∀ p ∈ K, ∀ q, dist q p < δ → (p,q) ∈ B.chart.target ∧ IsLeast {l | PiecewiseLength g O p q l} (rho B p q) ∧
      (intrinsicBoxDistance g O p q)^2 = normalSquare B (p,q) ∧
      pathLength g (fun t => (normalPath B (p,q) t).1) 0 1 = intrinsicBoxDistance g O p q
  positive_hessian : ∃ R > 0, ∀ p ∈ K, ∀ q, dist q p < R → ∀ v : Coord m, v ≠ 0 →
    0 < ordinaryHessian (normalSquare B) (p,q) v ∧ 0 < geodesicHessian g (normalSquare B) (p,q) v
  compact_minimizing_limit : ∃ R > 0, ∀ p ∈ K, ∀ q, dist q p < R → CompactMinimum B O p q (Metric.closedBall p R)
  leaving_cost : ∃ R > 0, ∃ δ > 0, δ ≤ R ∧ ∀ p ∈ K, ∀ q, dist q p < δ → ∀ w l, R ≤ dist w p →
    Visits g O p q w l → rho B p q < l
  strong_balls : ∀ window > 0, ∃ c > 0, ∀ p ∈ K, StrongNormalBall B O p c window
namespace GC06
theorem buildGC06 {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} (D : GC03Data g K I O)
    (A : GC04Data D) (B : GC05Data D) (hK : IsCompact K) (hKI : K ⊆ I) (hi : IsOpen I) (hio : I ⊆ O) (ho : IsOpen O)
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) O) (hp : ∀ p ∈ O, (g p).PosDef) : GC06Data B := by
  have sm (x) (h : x ∈ I) (i j) := ((hs i j) x (hio h)).contDiffAt (ho.mem_nhds (hio h))
  have dd (x) (h : x ∈ I) (i j) := (sm x h i j).differentiableAt (by simp)
  have gu (x) (h : x ∈ O) (i j) := (((hs i j) x h).contDiffAt (ho.mem_nhds h)).continuousAt
  have pos (x) (h : x ∈ I) := hp x (hio h)
  refine ⟨normalized_gauss A hi dd pos,?_,?_,compact_minimum_actual A B hK hi sm pos O hio gu,
    strict_leaving_cost A B hK hi sm pos O gu,fun window hw => strong_open_balls A B hK hKI hi hio sm pos window hw O hio gu⟩
  · obtain ⟨δ,hd,H⟩ := actual_distance_square A B hK hi sm pos O hio gu
    refine ⟨δ,hd,?_,?_⟩
    · let S := {u : Phase m | u.1 ∈ K ∧ dist u.2 u.1 < δ}
      have inc : S ⊆ B.chart.target := fun u h => (H u.1 h.1 u.2 h.2).1
      exact ((normal_square_laws B hi sm).1.mono inc).congr fun u h => (H u.1 h.1 u.2 h.2).2.2.2
    · intro p pk q hq
      obtain ⟨tgt,least,e,eq⟩ := H p pk q hq
      exact ⟨tgt,least,eq,(normalPath_length A B hi dd pos p q tgt).trans e.symm⟩
  · obtain ⟨r,hr,ord⟩ := compact_positive_ordinary_hessian A B hK hio hi hKI sm pos
    obtain ⟨s,hs,cov⟩ := compact_positive_covariant_hessian A B hK hio hi hKI sm pos
    exact ⟨min r s,lt_min hr hs,fun p pk q h v hv => ⟨ord p pk q (lt_min_iff.mp h).1 v hv,cov p pk q (lt_min_iff.mp h).2 v hv⟩⟩
#print axioms buildGC06
end GC06
end KnotHolonomy.ContractRevision20261117.SourceForward0306
