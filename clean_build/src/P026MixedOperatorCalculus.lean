import P012WholeOriginal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
open Set Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOperatorCalculus

universe u v w
variable {X : Type u} {V : Type v} {W : Type w}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Differentiate the actual inverse identity, retaining every tangent slot. -/
theorem inverse_parallel
    {U : Set X} (hU : IsOpen U) (x : X) (hx : x ∈ U)
    (E : X → V →L[ℝ] W) (F : X → W →L[ℝ] V)
    (hE : DifferentiableAt ℝ E x) (hF : DifferentiableAt ℝ F x)
    (hFE : ∀ y ∈ U, ∀ v, F y (E y v) = v)
    (hEF : ∀ w, E x (F x w) = w)
    (B : X → W →L[ℝ] W)
    (hP : ∀ w v, fderiv ℝ (fun y => E y v) x w + B w (E x v) = 0)
    (w : X) (z : W) : fderiv ℝ F x w z = F x (B w z) := by
  let v := F x z
  have he : E x v = z := hEF z
  have hi : (fun y => F y (E y v)) =ᶠ[𝓝 x] (fun _ => v) := by
    filter_upwards [hU.mem_nhds hx] with y hy using hFE y hy v
  have hd := hi.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply hF (hE.clm_apply (differentiableAt_const v))] at hd
  have hzero : fderiv ℝ (fun _ : X => v) x = 0 := (hasFDerivAt_const v x).fderiv
  rw [hzero] at hd
  have hv := congrArg (fun R => R w) hd
  have hp := eq_neg_of_add_eq_zero_left (hP w v)
  change F x (fderiv ℝ (fun y => E y v) x w) + fderiv ℝ F x w (E x v) = 0 at hv
  rw [hp, he, (F x).map_neg] at hv
  exact (eq_neg_of_add_eq_zero_right hv).trans (neg_neg _)

/-- The inverse coefficient law follows from the actual forward connection
law and the two actual inverse identities. -/
theorem inverse_connection
    {U : Set X} (hU : IsOpen U) (x : X) (hx : x ∈ U)
    (F : X → V →L[ℝ] W) (E : X → W →L[ℝ] V)
    (hF : DifferentiableAt ℝ F x) (hE : DifferentiableAt ℝ E x)
    (hEF : ∀ y ∈ U, ∀ v, E y (F y v) = v)
    (hFE : ∀ w, F x (E x w) = w)
    (A : X → V →L[ℝ] V) (B : X → W →L[ℝ] W)
    (hP : ∀ w v, fderiv ℝ (fun y => F y v) x w + B w (F x v) = F x (A w v))
    (w : X) (z : W) :
    fderiv ℝ E x w z + A w (E x z) = E x (B w z) := by
  let C (w : X) : W →L[ℝ] W := B w - (F x).comp ((A w).comp (E x))
  have hp : ∀ w v, fderiv ℝ (fun y => F y v) x w + C w (F x v) = 0 := by
    intro w v
    change fderiv ℝ (fun y => F y v) x w + (B w (F x v) - F x (A w (E x (F x v)))) = 0
    rw [hEF x hx v, ← add_sub_assoc, hP, sub_self]
  have hi := inverse_parallel hU x hx F E hF hE hEF hFE C hp w z
  change fderiv ℝ E x w z = E x (B w z - F x (A w (E x z))) at hi
  rw [(E x).map_sub, hEF x hx] at hi
  rw [hi, sub_add_cancel]

theorem inverse_connection_sub
    {U : Set X} (hU : IsOpen U) (x : X) (hx : x ∈ U)
    (F : X → V →L[ℝ] W) (E : X → W →L[ℝ] V)
    (hF : DifferentiableAt ℝ F x) (hE : DifferentiableAt ℝ E x)
    (hEF : ∀ y ∈ U, ∀ v, E y (F y v) = v)
    (hFE : ∀ w, F x (E x w) = w)
    (A : X → V →L[ℝ] V) (B : X → W →L[ℝ] W)
    (hP : ∀ w v, fderiv ℝ (fun y => F y v) x w + B w (F x v) = F x (A w v))
    (w : X) (z : W) :
    A w (E x z) = E x (B w z) - fderiv ℝ E x w z := by
  exact eq_sub_of_add_eq' (inverse_connection hU x hx F E hF hE hEF hFE A B hP w z)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOperatorCalculus
