import KnotHolonomy.ContractRevision20261029.ActualEndSmoothTestReadout

/-! The actual smooth end test is extended by zero to the real time line.
Compactness of its ORIGINAL physical test support supplies smoothness at
the boundary t=0. No assumption is made on the rough unknown at that end. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualEndCompactTestExtension
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open ActualEndSmoothTestReadout

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

def actualEndPositiveProduct (side : Bool) : TopologicalSpace.Opens
    (KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) × ℝ) :=
  ⟨{p | 0 < p.2},isOpen_lt continuous_const continuous_snd⟩

def actualEndPositiveProductHomeomorph (side : Bool) :
    actualEndPositiveProduct (K := K) side ≃ₜ
      (KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) ×
        Completion.PositiveTime) where
  toFun p := (p.val.1,⟨p.val.2,p.property⟩)
  invFun p := ⟨(p.1,p.2.val),p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem actualEndPositiveProductHomeomorph_contMDiff (side : Bool) :
    ContMDiff Completion.ambientEndModel Completion.ambientEndModel ∞
      (actualEndPositiveProductHomeomorph (K := K) side) := by
  have hf : ContMDiff Completion.ambientEndModel (𝓡 3) ∞
      (fun p : actualEndPositiveProduct (K := K) side => p.val.1) :=
    contMDiff_fst.comp contMDiff_subtype_val
  have ht : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞
      (fun p : actualEndPositiveProduct (K := K) side =>
        (⟨p.val.2,p.property⟩ : Completion.PositiveTime)) := by
    apply (ContMDiff.subtypeVal_comp_iff Completion.positiveTimeOpen _).mp
    exact contMDiff_snd.comp contMDiff_subtype_val
  exact hf.prodMk ht

variable (E : FramedSU2Bundle.{u} d G) (nu : ℕ) (z₀ : Circle)

def actualEndRealTimeTest (c : ℝ) (side : Bool) (a : CovariantTensor E 1) :
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) × ℝ → RealForm :=
  Function.extend (Subtype.val : actualEndPositiveProduct (K := K) side → _)
    (actualEndSignedTestReadout E nu z₀ c side a ∘ actualEndPositiveProductHomeomorph side)
    (fun _ => 0)

theorem actualEndRealTimeTest_atPositive (c : ℝ) (side : Bool) (a : CovariantTensor E 1)
    (p : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) ×
      Completion.PositiveTime) :
    actualEndRealTimeTest E nu z₀ c side a (p.1,p.2.val) =
      actualEndSignedTestReadout E nu z₀ c side a p := by
  change Function.extend (Subtype.val : actualEndPositiveProduct (K := K) side → _)
      _ (fun _ => 0) ((actualEndPositiveProductHomeomorph side).symm p).val = _
  rw [Subtype.val_injective.extend_apply]
  rfl

theorem actualEndRealTimeTest_hasCompactSupport (c : ℝ) (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (C : Set (ASDGeometry.Complement G)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen G side)
    (hsupp : ∀ q, q ∉ C → a q = 0) :
    HasCompactSupport (actualEndRealTimeTest E nu z₀ c side a) := by
  have hc := (actualEndSignedTestReadout_hasCompactSupport E nu z₀ c side anchor a C hC hCend hsupp).comp_isClosedEmbedding (actualEndPositiveProductHomeomorph side).isClosedEmbedding
  exact hc.extend_zero continuous_subtype_val

variable (J : ASDAdjoint.Geometry E) (D : ASDGeometry.MetricData G)
  (hD : ASDGeometry.MetricConditions G nu D)

include hD in
theorem actualEndRealTimeTest_contMDiff (c : ℝ) (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement G)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen G side)
    (hsupp : ∀ q, q ∉ C → a q = 0) :
    ContMDiff Completion.ambientEndModel 𝓘(ℝ,RealForm) ∞
      (actualEndRealTimeTest E nu z₀ c side a) := by
  have hc := (actualEndSignedTestReadout_hasCompactSupport E nu z₀ c side anchor a C hC hCend hsupp).comp_isClosedEmbedding (actualEndPositiveProductHomeomorph side).isClosedEmbedding
  exact ContMDiff.extend_zero hc
    ((actualEndSignedTestReadout_contMDiff E nu z₀ J D hD c side anchor a ha).comp
      (actualEndPositiveProductHomeomorph_contMDiff side))

#print axioms actualEndRealTimeTest_atPositive
#print axioms actualEndRealTimeTest_hasCompactSupport
#print axioms actualEndRealTimeTest_contMDiff
end KnotHolonomy.ContractRevision20261029.ActualEndCompactTestExtension
end
