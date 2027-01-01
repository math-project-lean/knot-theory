import KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTestJets
import KnotHolonomy.ContractRevision20261029.ActualSelfDualTarget

/-! Compact smooth test projection only. A physical rank-two test is
antisymmetrized and then projected by the original half-Hodge formula.
This changes no rough unknown or target source and adds no regularity
assumption on them. The original half factors are explicit. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalAlternatingTestProjection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.ActualHodgeSmoothTensor
open KnotHolonomy.ContractRevision20261029.ActualSelfDualTarget

section Algebra
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def actualTensorTwoAlternatingPart
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) W) : V [⋀^Fin 2]→L[ℝ] W where
  toContinuousMultilinearMap := (1/2 : ℝ) •
    (T - ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1) T)
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    have hv : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
    have he : v ∘ Equiv.swap (0 : Fin 2) 1 = v := by
      funext k
      fin_cases k <;> simp [hv]
    change (1/2 : ℝ) • (T v - T (v ∘ Equiv.swap (0 : Fin 2) 1)) = 0
    rw [he,sub_self,smul_zero]

theorem actualTensorTwoAlternatingPart_apply
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) W) (v : Fin 2 → V) :
    actualTensorTwoAlternatingPart T v =
      (1/2 : ℝ) • (T v - T (v ∘ Equiv.swap (0 : Fin 2) 1)) := rfl

theorem actualTensorTwoAlternatingPart_pair
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) W) (v w : V) :
    actualTensorTwoAlternatingPart T ![v,w] = (1/2 : ℝ) • (T ![v,w] - T ![w,v]) := by
  have he : ![v,w] ∘ Equiv.swap (0 : Fin 2) 1 = ![w,v] := by
    funext k
    fin_cases k <;> simp
  rw [actualTensorTwoAlternatingPart_apply,he]

theorem actualTensorTwoAlternatingPart_of_alternating (A : V [⋀^Fin 2]→L[ℝ] W) :
    actualTensorTwoAlternatingPart A.toContinuousMultilinearMap = A := by
  ext v
  have he : v = ![v 0,v 1] := by funext k; fin_cases k <;> rfl
  rw [he,actualTensorTwoAlternatingPart_pair]
  change (1/2 : ℝ) • (A ![v 0,v 1] - A ![v 1,v 0]) = A ![v 0,v 1]
  rw [actualTwoForm_swap A (v 0) (v 1)]
  module

theorem actualTensorTwoAlternatingPart_zero :
    actualTensorTwoAlternatingPart (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) W) = 0 := by
  ext v
  change (1/2 : ℝ) • ((0 : W) - 0) = 0
  simp only [sub_self,smul_zero]
end Algebra

universe u
variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
  (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)

def actualPhysicalAlternatingTest (T : CovariantTensor E 2) : ASDClosedGraph.TwoForm E :=
  fun q => actualTensorTwoAlternatingPart (T q)

theorem actualPhysicalAlternatingTest_smooth
    (T : CovariantTensor E 2)
    (hT : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel T) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    SmoothTensor AdjointModel (fun q => (actualPhysicalAlternatingTest E T q).toContinuousMultilinearMap) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  apply nativeSmoothTensor_of_smoothGlobalContractions AdjointModel
  intro X hX q
  have ha := smoothTensor_contraction_contMDiffAt AdjointModel T hT q X (fun i => hX i q)
  have hb := smoothTensor_contraction_contMDiffAt AdjointModel T hT q
    (fun j => X ((Equiv.swap (0 : Fin 2) 1) j)) (fun j => hX _ q)
  have hs := (ha.sub_section hb).const_smul_section (a := (1/2 : ℝ))
  change ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
    (fun x => (⟨x,(1/2 : ℝ) • (T x (fun i => X i x) -
      T x ((fun i => X i x) ∘ Equiv.swap (0 : Fin 2) 1))⟩ : TotalSpace AdjointModel (Fiber E))) q
  simpa only [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply',Function.comp_def] using hs

def actualPhysicalSelfDualTest (g : ASDGeometry.Metric G) (T : CovariantTensor E 2) :
    ASDClosedGraph.TwoForm E :=
  fun q => (1/2 : ℝ) • (actualPhysicalAlternatingTest E T q +
    ASDGeometry.hodgeAt G g q (actualPhysicalAlternatingTest E T q))

theorem actualPhysicalSelfDualTest_smooth
    (g : ASDGeometry.Metric G) (T : CovariantTensor E 2)
    (hT : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel T) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    SmoothTensor AdjointModel (fun q => (actualPhysicalSelfDualTest E g T q).toContinuousMultilinearMap) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hA := actualPhysicalAlternatingTest_smooth E J T hT
  have hH := actualHodge_smoothTensor E J ASDDomains.coefficientBasis g (actualPhysicalAlternatingTest E T) hA
  apply nativeSmoothTensor_of_smoothGlobalContractions AdjointModel
  intro X hX q
  have h1 := smoothTensor_contraction_contMDiffAt AdjointModel _ hA q X (fun i => hX i q)
  have h2 := smoothTensor_contraction_contMDiffAt AdjointModel _ hH q X (fun i => hX i q)
  have hs := (h1.add_section h2).const_smul_section (a := (1/2 : ℝ))
  simpa only [actualPhysicalSelfDualTest,ContinuousAlternatingMap.toContinuousMultilinearMap_smul,
    ContinuousAlternatingMap.toContinuousMultilinearMap_add,ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply'] using hs

theorem actualPhysicalSelfDualTest_isSelfDual
    (g : ASDGeometry.Metric G) (T : CovariantTensor E 2) (q : ASDGeometry.Complement G) :
    ASDGeometry.hodgeAt G g q (actualPhysicalSelfDualTest E g T q) = actualPhysicalSelfDualTest E g T q := by
  unfold actualPhysicalSelfDualTest
  rw [nativeHodgeAt_smul,nativeHodgeAt_add,actualHodgeAt_twice,add_comm]

theorem actualPhysicalSelfDualTest_support
    (g : ASDGeometry.Metric G) (T : CovariantTensor E 2)
    (C : Set (ASDGeometry.Complement G)) (hTC : ∀ q ∉ C, T q = 0) :
    ∀ q ∉ C, actualPhysicalSelfDualTest E g T q = 0 := by
  intro q hq
  simp only [actualPhysicalSelfDualTest,actualPhysicalAlternatingTest,hTC q hq,
    actualTensorTwoAlternatingPart_zero,nativeHodgeAt_zero,add_zero]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.smul_apply]
  change (1/2 : ℝ) • (0 : Fiber E q) = 0
  exact smul_zero _

#print axioms actualTensorTwoAlternatingPart_of_alternating
#print axioms actualPhysicalAlternatingTest_smooth
#print axioms actualPhysicalSelfDualTest_smooth
#print axioms actualPhysicalSelfDualTest_isSelfDual
#print axioms actualPhysicalSelfDualTest_support
end KnotHolonomy.ContractRevision20261029.ActualPhysicalAlternatingTestProjection
end
