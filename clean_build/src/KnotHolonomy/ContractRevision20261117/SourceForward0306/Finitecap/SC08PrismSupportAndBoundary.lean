import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08CompactTrackSupport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold MeasureTheory
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open SC01 SC07
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
local notation "R" => 𝓘(ℝ,ℝ)
local notation "IP" => I.prod (R)

theorem prism_of_pointwise_zero {P : M × ℝ → M}
    (hP : ContMDiff IP I ∞ P) (hc : Convex ℝ (range I)) (hclosed : IsClosed (range I))
    (k : ℕ) (a : NativeSmooth (M:=M) I (k+1)) (p : M)
    (hz : ∀ s ∈ Icc (0:ℝ) 1, a.val (P (p,s)) = 0) :
    (smoothHomotopyLower I hc hclosed hP k a).val p = 0 := by
  change (∫ t in (0:ℝ)..1, contractTime k
    ((a.val (P (p,t))).compContinuousLinearMap (mfderiv IP I P (p,t)))) = 0
  calc
    _ = ∫ _ : ℝ in (0:ℝ)..1, (0 : BaseForms (X := E) k) := ?_
    _ = 0 := intervalIntegral.integral_zero
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  let L : E × ℝ →L[ℝ] E := mfderiv IP I P (p,t)
  have h := congrArg (fun z : BaseForms (X := E) (k+1) =>
      contractTime k (z.compContinuousLinearMap L)) (hz t ht)
  have hL : (0 : BaseForms (X := E) (k+1)).compContinuousLinearMap L = 0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  exact h.trans ((congrArg (contractTime k) hL).trans (map_zero _))

theorem prism_time_vector_killed {P : M × ℝ → M} (hP : ContMDiff IP I ∞ P)
    (p : M) (hp : ∀ s : ℝ, P (p,s) = p) (t : ℝ) :
    mfderiv IP I P (p,t) (0,1) = 0 := by
  let q : ℝ → M × ℝ := fun s => (p,s)
  have hq : MDifferentiable R IP q := mdifferentiable_const.prodMk mdifferentiable_id
  have hpc : P ∘ q = fun _ : ℝ => p := funext hp
  have hd := mfderiv_comp t (hP.mdifferentiable (by simp) (q t)) (hq t)
  have hi : MDifferentiableAt R R (id : ℝ → ℝ) t := mdifferentiableAt_id
  have hconst : MDifferentiableAt R I (fun _ : ℝ => p) t := mdifferentiableAt_const
  have hq' := mfderiv_prodMk hconst hi
  rw [mfderiv_id,mfderiv_const] at hq'
  rw [hpc,mfderiv_const] at hd
  have he := DFunLike.congr_fun hd (1:ℝ)
  have hqOne : mfderiv R IP q t 1 = (0,1) := by
    exact (DFunLike.congr_fun hq' (1:ℝ)).trans (by rfl)
  change 0 = mfderiv IP I P (p,t) (mfderiv R IP q t 1) at he
  exact (he.trans (congrArg _ hqOne)).symm

theorem prism_zero_at_stationary_point {P : M × ℝ → M}
    (hP : ContMDiff IP I ∞ P) (hc : Convex ℝ (range I)) (hclosed : IsClosed (range I))
    (k : ℕ) (a : NativeSmooth (M:=M) I (k+1)) (p : M)
    (hp : ∀ s : ℝ, P (p,s) = p) :
    (smoothHomotopyLower I hc hclosed hP k a).val p = 0 := by
  change (∫ t in (0:ℝ)..1, contractTime k
    ((a.val (P (p,t))).compContinuousLinearMap (mfderiv IP I P (p,t)))) = 0
  calc
    _ = ∫ _ : ℝ in (0:ℝ)..1, (0 : BaseForms (X := E) k) := ?_
    _ = 0 := intervalIntegral.integral_zero
  apply intervalIntegral.integral_congr
  intro t _
  apply ContinuousAlternatingMap.ext
  intro v
  rw [contractTime_eval]
  let L : E × ℝ →L[ℝ] E := mfderiv IP I P (p,t)
  let V : Fin (k+1) → E × ℝ := @Fin.cons k (fun _ => E × ℝ) (0,1)
    ((ContinuousLinearMap.inl ℝ E ℝ) ∘ v)
  change (a.val (P (p,t))) (L ∘ V) = 0
  apply (a.val (P (p,t))).map_coord_zero (i := 0)
  change L (V 0) = 0
  have hV : V 0 = (0,1) := by simp [V]
  exact (congrArg L hV).trans (prism_time_vector_killed I hP p hp t)

#print axioms prism_of_pointwise_zero
#print axioms prism_zero_at_stationary_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
