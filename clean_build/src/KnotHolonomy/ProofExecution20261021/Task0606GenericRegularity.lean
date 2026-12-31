import KnotHolonomy.ProofExecution20261021.Task0606MollifierEnergy
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
Source-only preparation for the NEXT accepted batch. Opaque H is Type zero,
which includes each actual nu-space separately. No cone-space identification
or unverified TimeWeakGeneric/Actual dependency is used. The original compact
scalar-test predicate and required functional proofs are re-established here;
no successful private declaration is called or modified.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open Set Function Filter Topology MeasureTheory
open scoped SchwartzMap InnerProductSpace ContDiff

namespace KnotHolonomy.ProofExecution20261021.Task0606GenericRegularity
open Task0606TimeConvolution Task0606MollifierFamily Task0606MollifiedGraph
open Task0606MollifierEnergy

section Hilbert
variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Literal original scalar compact-Schwartz weak derivative relation.
Actual nu wrappers must identify this with their original predicate by rfl. -/
def WeakTimeDerivative (u du : TimeL2 H) : Prop :=
  ∀ phi : 𝓢(ℝ, ℝ), HasCompactSupport (phi : ℝ → ℝ) → ∀ x : H,
    (∫ t : ℝ, deriv (phi : ℝ → ℝ) t * ⟪u t,x⟫_ℝ) =
      -(∫ t : ℝ, phi t * ⟪du t,x⟫_ℝ)

/-- Actual rank-one L2 tensor, not a prescribed representative. -/
def testTensor (phi : 𝓢(ℝ, ℝ)) (x : H) : TimeL2 H :=
  (((ContinuousLinearMap.id ℝ ℝ).smulRight x).compLpL 2
    (volume : Measure ℝ)) (phi.toLp 2 (volume : Measure ℝ))

/-- Finite AE representative formula for the actual tensor class. -/
theorem testTensor_ae (phi : 𝓢(ℝ, ℝ)) (x : H) :
    (testTensor H phi x : ℝ → H) =ᵐ[volume] (fun t => phi t • x) := by
  let L : ℝ →L[ℝ] H := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  filter_upwards [L.coeFn_compLpL (phi.toLp 2 (volume : Measure ℝ)),
    phi.coeFn_toLp 2 (volume : Measure ℝ)] with t hL hphi
  change (L.compLpL 2 (volume : Measure ℝ)) (phi.toLp 2 (volume : Measure ℝ)) t = _
  calc
    _ = L ((phi.toLp 2 (volume : Measure ℝ)) t) := hL
    _ = L (phi t) := congrArg L hphi
    _ = phi t • x := rfl

/-- The real L2 tensor pairing equals its original scalar integral. -/
theorem testTensor_pairing (phi : 𝓢(ℝ, ℝ)) (x : H) (u : TimeL2 H) :
    ⟪testTensor H phi x,u⟫_ℝ = ∫ t : ℝ, phi t * ⟪u t,x⟫_ℝ := by
  rw [real_inner_comm, L2.inner_def (𝕜 := ℝ)]
  apply integral_congr_ae
  filter_upwards [testTensor_ae H phi x] with t ht
  rw [ht, real_inner_smul_right]

private def weakConstraint (phi : 𝓢(ℝ, ℝ)) (x : H) :
    (TimeL2 H × TimeL2 H) →L[ℝ] ℝ :=
  (innerSL ℝ (testTensor H (SchwartzMap.derivCLM ℝ ℝ phi) x)).comp
      (ContinuousLinearMap.fst ℝ (TimeL2 H) (TimeL2 H)) +
    (innerSL ℝ (testTensor H phi x)).comp
      (ContinuousLinearMap.snd ℝ (TimeL2 H) (TimeL2 H))

private theorem weakConstraint_apply (phi : 𝓢(ℝ, ℝ)) (x : H)
    (p : TimeL2 H × TimeL2 H) :
    weakConstraint H phi x p =
      (∫ t : ℝ, deriv (phi : ℝ → ℝ) t * ⟪p.1 t,x⟫_ℝ) +
        (∫ t : ℝ, phi t * ⟪p.2 t,x⟫_ℝ) := by
  change ⟪testTensor H (SchwartzMap.derivCLM ℝ ℝ phi) x,p.1⟫_ℝ +
    ⟪testTensor H phi x,p.2⟫_ℝ = _
  rw [testTensor_pairing, testTensor_pairing]
  rfl

/-- The same weak relation is a closed linear submodule, constructed from
continuous scalar constraints. It is not an assumed closure provider. -/
def weakTimeSubmodule : ClosedSubmodule ℝ (TimeL2 H × TimeL2 H) :=
  ⨅ (phi : 𝓢(ℝ, ℝ)) (_hphi : HasCompactSupport (phi : ℝ → ℝ)) (x : H),
    (⊥ : ClosedSubmodule ℝ ℝ).comap (weakConstraint H phi x)

/-- Exact raw-test characterization of the constructed closed submodule. -/
theorem mem_weakTimeSubmodule_iff (p : TimeL2 H × TimeL2 H) :
    p ∈ weakTimeSubmodule H ↔ WeakTimeDerivative H p.1 p.2 := by
  unfold WeakTimeDerivative
  simp only [weakTimeSubmodule, ClosedSubmodule.mem_iInf,
    ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot]
  constructor
  · intro hp phi hphi x
    have hz := hp phi hphi x
    rw [weakConstraint_apply] at hz
    exact eq_neg_of_add_eq_zero_left hz
  · intro hp phi hphi x
    rw [weakConstraint_apply]
    have hz := hp phi hphi x
    simp only [hz, neg_add_cancel]

/-- Compact product FTC for classical representatives. The original curve
itself is not required to be compactly supported, Schwartz or AC. -/
private theorem classical_classes_weak
    (U V : TimeL2 H) (f df : ℝ → H)
    (hU : U =ᵐ[volume] f) (hV : V =ᵐ[volume] df)
    (hf : ∀ t : ℝ, HasDerivAt f (df t) t) (hdf : Continuous df)
    (phi : 𝓢(ℝ, ℝ)) (hphi : HasCompactSupport (phi : ℝ → ℝ)) (h : H) :
    (∫ t : ℝ, deriv (phi : ℝ → ℝ) t * ⟪U t,h⟫_ℝ) =
      -(∫ t : ℝ, phi t * ⟪V t,h⟫_ℝ) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hpc : Continuous (deriv (phi : ℝ → ℝ)) :=
    (phi.smooth 1).continuous_deriv le_rfl
  have hq : Integrable (fun t : ℝ => phi t * ⟪f t,h⟫_ℝ) :=
    (phi.continuous.mul (hfc.inner continuous_const)).integrable_of_hasCompactSupport
      (by simpa only [Pi.mul_apply] using
        hphi.mul_right (f' := fun t => ⟪f t,h⟫_ℝ))
  have hi1 : Integrable (fun t : ℝ => deriv (phi : ℝ → ℝ) t * ⟪f t,h⟫_ℝ) :=
    (hpc.mul (hfc.inner continuous_const)).integrable_of_hasCompactSupport
      (by simpa only [Pi.mul_apply] using
        hphi.deriv.mul_right (f' := fun t => ⟪f t,h⟫_ℝ))
  have hi2 : Integrable (fun t : ℝ => phi t * ⟪df t,h⟫_ℝ) :=
    (phi.continuous.mul (hdf.inner continuous_const)).integrable_of_hasCompactSupport
      (by simpa only [Pi.mul_apply] using
        hphi.mul_right (f' := fun t => ⟪df t,h⟫_ℝ))
  have hqder (t : ℝ) :
      HasDerivAt (fun s : ℝ => phi s * ⟪f s,h⟫_ℝ)
        (deriv (phi : ℝ → ℝ) t * ⟪f t,h⟫_ℝ + phi t * ⟪df t,h⟫_ℝ) t := by
    have hi : HasDerivAt (fun s : ℝ => ⟪f s,h⟫_ℝ) ⟪df t,h⟫_ℝ t := by
      simpa only [inner_zero_right, zero_add] using
        (hf t).inner ℝ (hasDerivAt_const t h)
    exact (phi.hasDerivAt t).mul hi
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hqder (hi1.add hi2) hq
  have hsplit := integral_add hi1 hi2
  rw [hsplit] at hz
  have he := eq_neg_of_add_eq_zero_left hz
  calc
    _ = ∫ t : ℝ, deriv (phi : ℝ → ℝ) t * ⟪f t,h⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [hU] with t ht
      change U t = f t at ht
      rw [ht]
    _ = -(∫ t : ℝ, phi t * ⟪df t,h⟫_ℝ) := he
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hV] with t ht
      change V t = df t at ht
      rw [ht]


/-- Schwartz rank-one tensors have their genuine original weak derivative. -/
theorem testTensor_weakTime (phi : 𝓢(ℝ, ℝ)) (x : H) :
    WeakTimeDerivative H (testTensor H phi x)
      (testTensor H (SchwartzMap.derivCLM ℝ ℝ phi) x) := by
  have hf (t : ℝ) :
      HasDerivAt (fun s : ℝ => phi s • x) (deriv (phi : ℝ → ℝ) t • x) t := by
    let L : ℝ →L[ℝ] H := (ContinuousLinearMap.id ℝ ℝ).smulRight x
    exact L.hasFDerivAt.comp_hasDerivAt t (phi.hasDerivAt t)
  have hdf : Continuous (fun t : ℝ => deriv (phi : ℝ → ℝ) t • x) :=
    (SchwartzMap.derivCLM ℝ ℝ phi).continuous.smul continuous_const
  intro psi hpsi y
  exact classical_classes_weak H
    (testTensor H phi x) (testTensor H (SchwartzMap.derivCLM ℝ ℝ phi) x)
    (fun t => phi t • x) (fun t => deriv (phi : ℝ → ℝ) t • x)
    (testTensor_ae H phi x) (testTensor_ae H (SchwartzMap.derivCLM ℝ ℝ phi) x)
    hf hdf psi hpsi y

section Complete
variable [CompleteSpace H]

private theorem scalar_integral_pairing (v : TimeL2 H)
    (g : ℝ → ℝ) (hg : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) g)
    (hs : HasCompactSupport g) (x : H) :
    ⟪x, ∫ t : ℝ, g t • v t⟫_ℝ = ∫ t : ℝ, g t * ⟪v t,x⟫_ℝ := by
  have hv := (Lp.memLp v).locallyIntegrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hi := hv.integrable_smul_left_of_hasCompactSupport hg.continuous hs
  calc
    _ = ∫ t : ℝ, (innerSL ℝ x) (g t • v t) :=
      ((innerSL ℝ x).integral_comp_comm hi).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change ⟪x,g t • v t⟫_ℝ = g t * ⟪v t,x⟫_ℝ
        rw [real_inner_smul_right, real_inner_comm]

/-- Original compact scalar tests uniquely determine the L2 weak derivative. -/
theorem weakTime_unique {u v v' : TimeL2 H}
    (hv : WeakTimeDerivative H u v) (hv' : WeakTimeDerivative H u v') : v = v' := by
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp v).locallyIntegrable (by norm_num : (1 : ENNReal) ≤ 2))
    ((Lp.memLp v').locallyIntegrable (by norm_num : (1 : ENNReal) ≤ 2))
  intro g hg hs
  apply ext_inner_left ℝ
  intro x
  rw [scalar_integral_pairing H v g hg hs x,
    scalar_integral_pairing H v' g hg hs x]
  have h1 := hv (hs.toSchwartzMap hg) (by exact hs) x
  have h2 := hv' (hs.toSchwartzMap hg) (by exact hs) x
  change (∫ t : ℝ, deriv g t * ⟪u t,x⟫_ℝ) =
    -(∫ t : ℝ, g t * ⟪v t,x⟫_ℝ) at h1
  change (∫ t : ℝ, deriv g t * ⟪u t,x⟫_ℝ) =
    -(∫ t : ℝ, g t * ⟪v' t,x⟫_ℝ) at h2
  exact neg_injective (h1.symm.trans h2)

private theorem smooth_weakTime (u : TimeL2 H) (n : ℕ) :
    WeakTimeDerivative H (smooth n u) (dtSmooth n u) := by
  intro phi hphi x
  exact classical_classes_weak H (smooth n u) (dtSmooth n u)
    (pointConvolution (rho n) u) (pointConvolution (deriv (rho n)) u)
    ((pointConvolution_memLp (rho n) (rho_continuous n)
      (rho_hasCompactSupport n) u).coeFn_toLp)
    ((pointConvolution_memLp (deriv (rho n)) (rho_deriv_continuous n)
      (rho_deriv_hasCompactSupport n) u).coeFn_toLp)
    (mollified_hasDerivAt u (rho n) (rho_contDiff n) (rho_hasCompactSupport n))
    (pointConvolution_continuous (deriv (rho n)) (rho_deriv_continuous n)
      (rho_deriv_hasCompactSupport n) u) phi hphi x

/-- Generic inverse regularity on the SAME A graph and SAME real time L2.
Only selfadjointness and the original compact tensor identity are inputs. -/
theorem inverseRegularity
    (A : LinearPMap (RingHom.id ℝ) H H) (hA : IsSelfAdjoint A)
    (u z : TimeL2 H) (hweak : MinusTensorIdentity A u z) :
    ∃ dt a : TimeL2 H,
      WeakTimeDerivative H u dt ∧
      (∀ᵐ t : ℝ ∂volume, (u t,a t) ∈ A.graph) ∧
      z = a-dt ∧ ‖dt‖ ^ 2 + ‖a‖ ^ 2 = ‖z‖ ^ 2 := by
  have hc := mollified_outputs_cauchy A hA u z hweak
  obtain ⟨dt,hdt⟩ := cauchySeq_tendsto_of_complete hc.1
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc.2
  have htime : WeakTimeDerivative H u dt := by
    apply (mem_weakTimeSubmodule_iff H (u,dt)).mp
    apply (weakTimeSubmodule H).isClosed.mem_of_tendsto
      ((smooth_tendsto u).prodMk_nhds hdt)
    exact Eventually.of_forall fun n =>
      (mem_weakTimeSubmodule_iff H (smooth n u,dtSmooth n u)).mpr
        (smooth_weakTime H u n)
  have hspace : ∀ᵐ t : ℝ ∂volume, (u t,a t) ∈ A.graph := by
    have hgraph : IsClosed (A.graph : Set (H × H)) := hA.isClosed
    obtain ⟨ns,hns,hu⟩ :=
      (tendstoInMeasure_of_tendsto_Lp (smooth_tendsto u)).exists_seq_tendsto_ae
    obtain ⟨ms,hms,hs⟩ :=
      (tendstoInMeasure_of_tendsto_Lp
        (ha.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
    have hmem : ∀ᵐ t : ℝ ∂volume, ∀ n : ℕ,
        (smooth n u t,spatialSmooth n u z t) ∈ A.graph :=
      ae_all_iff.2 fun n => mollified_spatial_graph_ae A hA u z hweak n
    filter_upwards [hu,hs,hmem] with t hut hst hmt
    exact hgraph.mem_of_tendsto
      ((hut.comp hms.tendsto_atTop).prodMk_nhds hst)
      (Eventually.of_forall fun k => hmt (ns (ms k)))
  have hid (n : ℕ) : spatialSmooth n u z-dtSmooth n u = smooth n z := by
    change (smooth n z+dtSmooth n u)-dtSmooth n u = smooth n z
    abel
  have hminus : Tendsto (fun n : ℕ => smooth n z) atTop (𝓝 (a-dt)) := by
    convert ha.sub hdt using 1
    funext n
    exact (hid n).symm
  have heq : z = a-dt := tendsto_nhds_unique (smooth_tendsto z) hminus
  have hen : Tendsto (fun n : ℕ => ‖smooth n z‖ ^ 2) atTop
      (𝓝 (‖dt‖ ^ 2 + ‖a‖ ^ 2)) := by
    convert (hdt.norm.pow 2).add (ha.norm.pow 2) using 1
    funext n
    exact (mollified_plus_minus_energy A hA u z hweak n).2.symm
  have hnorm : ‖dt‖ ^ 2 + ‖a‖ ^ 2 = ‖z‖ ^ 2 :=
    tendsto_nhds_unique hen ((smooth_tendsto z).norm.pow 2)
  exact ⟨dt,a,htime,hspace,heq,hnorm⟩

end Complete
end Hilbert
end KnotHolonomy.ProofExecution20261021.Task0606GenericRegularity
