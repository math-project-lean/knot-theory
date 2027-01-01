import KnotHolonomy.ContractRevision20261020.PositiveWeights
import KnotHolonomy.ContractRevision20261020.PositiveWeightCoreAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Scalar products in the actual original full uniformizing source.
The logarithmic scalar lift is the logarithm of the SAME positive lift
required by the revised input, including its axis and its deck identity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativePositiveScalarOrbifoldAlgebra
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeCovariantCalculus

private theorem nativeScalarModelTensor_contDiffOn {n p m : ℕ}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Model m → ℝ)
    (t : Model m → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (U : Set (Model m)) (hf : ContDiffOn ℝ ∞ f U) (ht : ContDiffOn ℝ ∞ t U) :
    ContDiffOn ℝ ∞ (fun z => f z • t z) U := hf.smul ht

private theorem native_add_neg_one_smul_eq_sub {V : Type*}
    [AddCommGroup V] [Module ℝ V] (a b : V) :
    a + (-1 : ℝ) • b = a-b := by
  rw [neg_one_smul,sub_eq_add_neg]

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

/-- Full-source positivity is used on the original selected scalar lift;
no second off-axis-only logarithmic extension is selected. -/
theorem positiveOrbifoldScalar_log
    (phi : ASDGeometry.Complement G → ℝ)
    (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.PositiveOrbifoldScalar E atlas phi) :
    KnotHolonomy.FullContracts20261013.ASDDomains.OrbifoldScalar E atlas
      (fun q => Real.log (phi q)) := by
  intro s
  obtain ⟨f,hf,hmatch,hdeck,hpositive⟩ := hphi s
  refine ⟨fun z => Real.log (f z),hf.log (fun z hz => (hpositive z hz).ne'),?_,?_⟩
  · intro z
    exact congrArg Real.log (hmatch z)
  · intro k z hz
    exact congrArg Real.log (hdeck k z hz)

/-- Both factors use the same original cover point and deck action. -/
theorem nativeOrbifoldSmoothTensor_scalar (p : ℕ)
    (phi : ASDGeometry.Complement G → ℝ)
    (T : ASDAdjoint.CovariantTensor E p)
    (hphi : KnotHolonomy.FullContracts20261013.ASDDomains.OrbifoldScalar E atlas phi)
    (hT : ASDAdjoint.OrbifoldSmoothTensor E atlas p T) :
    ASDAdjoint.OrbifoldSmoothTensor E atlas p (fun q => phi q • T q) := by
  intro s
  obtain ⟨f,hf,hmatch,hdeck⟩ := hphi s
  obtain ⟨t,ht,tmatch,tdeck⟩ := hT s
  refine ⟨fun z => f z • t z,nativeScalarModelTensor_contDiffOn f t _ hf ht,?_,?_⟩
  · intro z v
    simp only [ContinuousMultilinearMap.smul_apply,hmatch,tmatch,map_smul]
  · intro k z hz v
    simp only [ContinuousMultilinearMap.smul_apply,hdeck k z hz,tdeck k z hz,map_smul]

theorem nativeOrbifoldSmoothTensor_sub (p : ℕ)
    (T U : ASDAdjoint.CovariantTensor E p)
    (hT : ASDAdjoint.OrbifoldSmoothTensor E atlas p T)
    (hU : ASDAdjoint.OrbifoldSmoothTensor E atlas p U) :
    ASDAdjoint.OrbifoldSmoothTensor E atlas p (fun q => T q-U q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hneg := nativeOrbifoldSmoothTensor_smul E atlas p (-1 : ℝ) U hU
  have hadd := nativeOrbifoldSmoothTensor_add E atlas p T (fun q => (-1 : ℝ) • U q) hT hneg
  have heq : (fun q => T q+(-1 : ℝ) • U q) = (fun q => T q-U q) := by
    funext q
    exact native_add_neg_one_smul_eq_sub (T q) (U q)
  exact heq ▸ hadd

theorem regularEndRescaling_log_contMDiff
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => Real.log (phi q)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro q
  exact (Real.contDiffAt_log.mpr ((hphi.1.2.1 q).1.ne')).contMDiffAt.comp q
    hphi.1.1.contMDiffAt

#print axioms positiveOrbifoldScalar_log
#print axioms nativeOrbifoldSmoothTensor_scalar

end KnotHolonomy.ContractRevision20261020.NativePositiveScalarOrbifoldAlgebra
