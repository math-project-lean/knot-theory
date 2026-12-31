import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupPhysicalFrameCoordinates

/-! # Genuine smooth unitary trivialization on the nonzero blow-up fibers -/
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped Topology ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupPhysicalTrivializationTo (p : BlowupLineTotal) : LocalBlowup × ℂ :=
  (p.proj, physicalHermitian (blowupPhysicalUnitSection p.proj).val p.snd.val)

def blowupPhysicalTrivializationFrom (q : LocalBlowup × ℂ) : BlowupLineTotal :=
  ⟨q.1, q.2 • blowupPhysicalUnitSection q.1⟩

theorem blowupPhysicalTrivializationTo_smoothAt (p : BlowupLineTotal)
    (hp : localBlowdown p.proj ≠ 0) :
    ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) ∞
      blowupPhysicalTrivializationTo p := by
  have hbase := Bundle.contMDiff_proj (F := ℂ) (IB := 𝓘(ℝ, ℂ × ℂ)) (n := ∞) BlowupLineFiber
  have he := (blowupPhysicalUnitSection_value_smoothAt p.proj hp).comp p (hbase p)
  have hcoef := (physicalHermitianBilinear.contDiff.contMDiff.contMDiffAt.comp p he).clm_apply
    (blowupLineTotal_vector_smooth p)
  exact (hbase p).prodMk hcoef

theorem blowupPhysicalTrivializationFrom_smoothAt (q : LocalBlowup × ℂ)
    (hq : localBlowdown q.1 ≠ 0) :
    ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) ∞
      blowupPhysicalTrivializationFrom q := by
  have hfst : ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      (Prod.fst : LocalBlowup × ℂ → LocalBlowup) q := contMDiffAt_fst
  have hsnd : ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (Prod.snd : LocalBlowup × ℂ → ℂ) q := contMDiffAt_snd
  have he := (blowupPhysicalUnitSection_value_smoothAt q.1 hq).comp q hfst
  rcases localBlowupCharts_cover q.1 with hn | hs
  · apply ((blowupLineTrivialization false).contMDiffAt_iff
      (show blowupPhysicalTrivializationFrom q ∈ (blowupLineTrivialization false).source from hn)).mpr
    refine ⟨hfst, ?_⟩
    have hf := (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contMDiff.contMDiffAt.comp q he
    exact ((ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff.contMDiffAt.comp q hsnd).clm_apply hf
  · apply ((blowupLineTrivialization true).contMDiffAt_iff
      (show blowupPhysicalTrivializationFrom q ∈ (blowupLineTrivialization true).source from hs)).mpr
    refine ⟨hfst, ?_⟩
    have hf := (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.contMDiff.contMDiffAt.comp q he
    exact ((ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff.contMDiffAt.comp q hsnd).clm_apply hf

def blowupPhysicalTrivialization :
    Bundle.Trivialization ℂ (Bundle.TotalSpace.proj : BlowupLineTotal → LocalBlowup) where
  toFun := blowupPhysicalTrivializationTo
  invFun := blowupPhysicalTrivializationFrom
  source := {p | localBlowdown p.proj ≠ 0}
  target := {x : LocalBlowup | localBlowdown x ≠ 0} ×ˢ univ
  map_source' _ hp := ⟨hp, mem_univ _⟩
  map_target' _ hq := hq.1
  left_inv' p hp := by
    cases p with
    | mk x v =>
      apply congrArg (fun w : BlowupLineFiber x => (⟨x, w⟩ : BlowupLineTotal))
      exact tautological_unit_reconstruct (localBlowupSphere x) (blowupPhysicalUnitSection x)
        (blowupPhysicalUnitSection_unit x hp) v
  right_inv' q hq := by
    apply Prod.ext
    · rfl
    change physicalHermitian (blowupPhysicalUnitSection q.1).val
      (q.2 • (blowupPhysicalUnitSection q.1).val) = q.2
    rw [physicalHermitian_smul_right, blowupPhysicalUnitSection_unit q.1 hq.1, mul_one]
  open_source := (isOpen_ne.preimage localBlowdown_continuous).preimage
    (Bundle.contMDiff_proj (F := ℂ) (IB := 𝓘(ℝ, ℂ × ℂ)) (n := ∞) BlowupLineFiber).continuous
  open_target := (isOpen_ne.preimage localBlowdown_continuous).prod isOpen_univ
  continuousOn_toFun := fun p hp => (blowupPhysicalTrivializationTo_smoothAt p hp).continuousAt.continuousWithinAt
  continuousOn_invFun := fun q hq => (blowupPhysicalTrivializationFrom_smoothAt q hq.1).continuousAt.continuousWithinAt
  baseSet := {x | localBlowdown x ≠ 0}
  open_baseSet := isOpen_ne.preimage localBlowdown_continuous
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

instance blowupPhysicalTrivialization_isLinear : blowupPhysicalTrivialization.IsLinear ℂ where
  linear x _ := ((physicalHermitianFunctional (blowupPhysicalUnitSection x).val).toLinearMap.comp
    (tautologicalFiber (localBlowupSphere x)).subtype).isLinear

end KnotHolonomy.Dots.Development.ImmersedCobordism
