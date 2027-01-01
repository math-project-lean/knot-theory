import DG07NormalizedDiagonalEvaluation
import DG07OrdinaryCrossSupport
import DG07RelativeSupportCup
import DG07CapCupReadback

/-! The actual supported degree-eight product in the incoming diagonal
tube. The cross is first transported through the genuine two-open-set
comparison; its cup with the same Thom cochain has diagonal intersection
support. That support is enlarged by an actual pair map into the selected
radial support of C_AB = K_A union K_B. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap SC20Actual SC22 SC24
open AD02Reentry1015

def tubeInclusion {Y : TopCat.{0}} (T : Set (Y × Y)) : C(T,Y × Y) :=
  ⟨Subtype.val,continuous_subtype_val⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance dg07DiagonalSupportT2 : T2Space (doubleTop x d n hn) :=
  GC01.actualAuxiliaryDouble_hausdorff x d n hn

def tubeOffDiagonal (D6 : OriginalDG06DiagonalOutput x d n hn) : Set D6.tube :=
  {z | z.val.1 ≠ z.val.2}

def tubeOffCross (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) : Set D6.tube :=
  tubeInclusion D6.tube ⁻¹'
    (originalCrossLeftComplement x d n hn A ∪ originalCrossRightComplement x d n hn B)

theorem tubeOffDiagonal_open (D6 : OriginalDG06DiagonalOutput x d n hn) :
    IsOpen (tubeOffDiagonal x d n hn D6) :=
  (isClosed_eq (continuous_fst.comp continuous_subtype_val)
    (continuous_snd.comp continuous_subtype_val)).isOpen_compl

theorem tubeOffCross_open (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) : IsOpen (tubeOffCross x d n hn D6 A B) :=
  ((originalCrossLeftComplement_open x d n hn A).union
    (originalCrossRightComplement_open x d n hn B)).preimage continuous_subtype_val

def tubeSupportedCross (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    RelativeCochain (ordinarySubsetPair (tubeOffCross x d n hn D6 A B)) 4 :=
  relativePullback
    (supportPullbackPairMap (tubeInclusion D6.tube)
      (originalCrossLeftComplement x d n hn A ∪ originalCrossRightComplement x d n hn B)) 4
    (originalProductSupportedCrossCup x d n hn A B)

theorem tubeSupportedCross_closed (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    relativeCochainD (ordinarySubsetPair (tubeOffCross x d n hn D6 A B)) 4
      (tubeSupportedCross x d n hn D6 A B) = 0 :=
  relativePullback_closed _ 4 _ (originalProductSupportedCrossCup_closed x d n hn A B)

def tubeThomValue (D6 : OriginalDG06DiagonalOutput x d n hn) :
    RelativeCochain (ordinarySubsetPair (tubeOffDiagonal x d n hn D6)) 4 :=
  D6.thom ≫ PD12.originalRationalValueCast

theorem tubeThomValue_closed (D6 : OriginalDG06DiagonalOutput x d n hn) :
    relativeCochainD (ordinarySubsetPair (tubeOffDiagonal x d n hn D6)) 4
      (tubeThomValue x d n hn D6) = 0 := by
  have h := D6.thom_closed
  change (relQ (tubeDiagonalPair D6.tube)).d 5 4 ≫ D6.thom = 0 at h
  change (relQ (tubeDiagonalPair D6.tube)).d 5 4 ≫
    D6.thom ≫ PD12.originalRationalValueCast = 0
  rw [← Category.assoc,h,zero_comp]

def tubeSupportedThomCupLift (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    OrdinarySupportLift (tubeOffDiagonal x d n hn D6) (tubeOffCross x d n hn D6 A B) 7
      (relativeSupportCup (tubeOffDiagonal x d n hn D6) (tubeOffCross x d n hn D6 A B) 4 4
        (tubeThomValue x d n hn D6) (tubeSupportedCross x d n hn D6 A B)) :=
  ordinaryRelativeCup44 _ _ (tubeOffDiagonal_open x d n hn D6)
    (tubeOffCross_open x d n hn D6 A B) _ _
    (tubeThomValue_closed x d n hn D6) (tubeSupportedCross_closed x d n hn D6 A B)

def tubeRadialSupport (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) : Set D6.tube :=
  tubeInclusion D6.tube ⁻¹' (originalDiagonalSupport x d n hn D6 A B).val

theorem tubeRadialSupport_complement (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    (tubeRadialSupport x d n hn D6 A B)ᶜ ⊆
      tubeOffDiagonal x d n hn D6 ∪ tubeOffCross x d n hn D6 A B := by
  intro z hz
  by_cases hdiag : z.val.1 = z.val.2
  · right
    by_contra hcross
    have hKA : z.val.1 ∈ (originalPhysicalSupport x d n hn A).val := by
      by_contra hA
      apply hcross
      exact Or.inl hA
    have hC : z.val.1 ∈ (originalPairSupport x d n hn A B).val :=
      originalPairSupport_left x d n hn A B hKA
    have hZ : (z.val.1,z.val.1) ∈ (originalDiagonalSupport x d n hn D6 A B).val :=
      interior_subset ((originalDiagonalSupport_spec x d n hn D6 A B).1
        ⟨z.val.1,hC,rfl⟩)
    apply hz
    change z.val ∈ (originalDiagonalSupport x d n hn D6 A B).val
    convert hZ using 1
    exact Prod.ext rfl hdiag.symm
  · exact Or.inl hdiag

/-- The requested supported relative product uses the actual radial Z
chosen for the two actual compact inverse supports. -/
def actualRadialThomCross (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    RelativeCochain (ordinarySubsetPair (tubeRadialSupport x d n hn D6 A B)ᶜ) 8 :=
  relativePullback (supportSubsetPairMap _ _ (tubeRadialSupport_complement x d n hn D6 A B)) 8
    (tubeSupportedThomCupLift x d n hn D6 A B).cochain

theorem actualRadialThomCross_closed (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    relativeCochainD (ordinarySubsetPair (tubeRadialSupport x d n hn D6 A B)ᶜ) 8
      (actualRadialThomCross x d n hn D6 A B) = 0 :=
  relativePullback_closed _ 8 _ (tubeSupportedThomCupLift x d n hn D6 A B).closed

theorem actualRadialThomCross_forget (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    relativeForget (ordinarySubsetPair (tubeRadialSupport x d n hn D6 A B)ᶜ) 8
      (actualRadialThomCross x d n hn D6 A B) =
    relativeForget
      (ordinaryUnionPair (tubeOffDiagonal x d n hn D6) (tubeOffCross x d n hn D6 A B)) 8
      (tubeSupportedThomCupLift x d n hn D6 A B).cochain :=
  supportSubset_forget _ _ _ 8 _

/-- The same relative product also evaluates on the original
diagonal-relative cycle. This does not assert that the chosen raw product
representative is a cycle modulo the smaller radial complement. -/
def actualDiagonalRelativeThomCross (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    RelativeCochain (ordinarySubsetPair (tubeOffDiagonal x d n hn D6)) 8 :=
  relativePullback (supportSubsetPairMap _ _ (Set.subset_union_left)) 8
    (tubeSupportedThomCupLift x d n hn D6 A B).cochain

theorem actualDiagonalRelativeThomCross_closed (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    relativeCochainD (ordinarySubsetPair (tubeOffDiagonal x d n hn D6)) 8
      (actualDiagonalRelativeThomCross x d n hn D6 A B) = 0 :=
  relativePullback_closed _ 8 _ (tubeSupportedThomCupLift x d n hn D6 A B).closed

theorem actualDiagonalRelativeThomCross_forget (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    relativeForget (ordinarySubsetPair (tubeOffDiagonal x d n hn D6)) 8
      (actualDiagonalRelativeThomCross x d n hn D6 A B) =
    relativeForget (ordinarySubsetPair (tubeRadialSupport x d n hn D6 A B)ᶜ) 8
      (actualRadialThomCross x d n hn D6 A B) := by
  unfold actualDiagonalRelativeThomCross
  rw [supportSubset_forget,actualRadialThomCross_forget]

theorem actualDiagonalRelativeThomCross_cycle_readback (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    (actualDiagonalRelativeThomCross x d n hn D6 A B).hom
      (((relQ (tubeDiagonalPair D6.tube)).iCycles 8).hom D6.product_support_cycle) =
    (relativeForget (ordinarySubsetPair (tubeRadialSupport x d n hn D6 A B)ᶜ) 8
      (actualRadialThomCross x d n hn D6 A B)).hom D6.product_representative := by
  rw [← D6.product_readback]
  change (relativeForget (ordinarySubsetPair (tubeOffDiagonal x d n hn D6)) 8
      (actualDiagonalRelativeThomCross x d n hn D6 A B)).hom D6.product_representative = _
  rw [actualDiagonalRelativeThomCross_forget]
  rfl

theorem tubeOriginalCross_pullback (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    cochainPullback (TopCat.toSSet.map (TopCat.ofHom (tubeInclusion D6.tube))) 4
      (originalProductCrossCup x d n hn A B) =
    cochainPullback (tubePairMap D6.tube) 4 (originalClassCrossCup x d n hn A B) := by
  apply SC28ComplexPairing.cochain_ext_simplex _ 4
  intro s
  rw [simplexValue_pullback]
  change simplexValue _ 4
    (cochainPullback (ordinaryProductSimplices (doubleTop x d n hn)) 4
      (originalClassCrossCup x d n hn A B)) _ = _
  rw [simplexValue_pullback,simplexValue_pullback]
  rfl

theorem tubeSupportedCross_cap (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    (relativeForget (ordinarySubsetPair (tubeOffCross x d n hn D6 A B)) 4
      (tubeSupportedCross x d n hn D6 A B)).hom (actualDG06CapChain x d n hn D6) =
    (originalClassCrossCup x d n hn A B).hom
      (actualDG06ProductCapChain x d n hn D6) := by
  unfold tubeSupportedCross
  rw [relativePullback_forget,supportPullbackPairMap_right]
  have h := originalProductSupportedCrossCup_on_cycle x d n hn A B
    (((qPush (TopCat.ofHom (tubeInclusion D6.tube))).f 4).hom
      (actualDG06CapChain x d n hn D6))
    (projectedCycle_closed (TopCat.ofHom (tubeInclusion D6.tube)) _ D6.cap_closed)
  change (cochainPullback (TopCat.toSSet.map (TopCat.ofHom (tubeInclusion D6.tube))) 4
      (relativeForget (originalProductSupportPair x d n hn A B) 4
        (originalProductSupportedCrossCup x d n hn A B))).hom
        (actualDG06CapChain x d n hn D6) =
    (cochainPullback (TopCat.toSSet.map (TopCat.ofHom (tubeInclusion D6.tube))) 4
      (originalProductCrossCup x d n hn A B)).hom (actualDG06CapChain x d n hn D6) at h
  rw [tubeOriginalCross_pullback] at h
  exact h

theorem tubeProductRepresentative_relative_closed (D6 : OriginalDG06DiagonalOutput x d n hn) :
    (((ordinarySubsetPair (tubeOffDiagonal x d n hn D6)).chainComplex rationalCoeff).d 8 7).hom
      ((((ordinarySubsetPair (tubeOffDiagonal x d n hn D6)).chainComplexπ rationalCoeff).f 8).hom
        D6.product_representative) = 0 := by
  change ((relQ (tubeDiagonalPair D6.tube)).d 8 7).hom
    ((pairπ (tubeDiagonalPair D6.tube) 8).hom D6.product_representative) = 0
  rw [D6.product_readback]
  exact ConcreteCategory.congr_hom ((relQ (tubeDiagonalPair D6.tube)).iCycles_d 8 7)
    D6.product_support_cycle

/-- Evaluation is preserved through both actual support comparisons.
Only the original diagonal-relative cycle condition on c8 is used. -/
theorem actualRadialThomCross_on_product (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    (relativeForget (ordinarySubsetPair (tubeRadialSupport x d n hn D6 A B)ᶜ) 8
      (actualRadialThomCross x d n hn D6 A B)).hom D6.product_representative =
    (originalClassCrossCup x d n hn A B).hom
      (actualDG06ProductCapChain x d n hn D6) := by
  rw [actualRadialThomCross_forget]
  have h := (tubeSupportedThomCupLift x d n hn D6 A B).forget_on_left_relative_cycle
    D6.product_representative (tubeProductRepresentative_relative_closed x d n hn D6)
  have hf := ConcreteCategory.congr_hom
    (relativeSupportCup_forget (tubeOffDiagonal x d n hn D6) (tubeOffCross x d n hn D6 A B)
      4 4 (tubeThomValue x d n hn D6) (tubeSupportedCross x d n hn D6 A B))
    D6.product_representative
  refine (h.symm.trans hf).trans ?_
  have hc := rationalAW_complexCup_evaluation (TopCat.of D6.tube) 4 4
    (pairπ (tubeDiagonalPair D6.tube) 4 ≫ D6.thom)
    (relativeForget (ordinarySubsetPair (tubeOffCross x d n hn D6 A B)) 4
      (tubeSupportedCross x d n hn D6 A B)) D6.product_representative
  exact hc.trans (tubeSupportedCross_cap x d n hn D6 A B)

theorem actualRadialThomCross_pairing (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    (relativeForget (ordinarySubsetPair (tubeRadialSupport x d n hn D6 A B)ᶜ) 8
      (actualRadialThomCross x d n hn D6 A B)).hom D6.product_representative =
      originalIntersectionPairing x d n hn A B :=
  (actualRadialThomCross_on_product x d n hn D6 A B).trans
    (actual_normalized_diagonal_pairing x d n hn D6 A B)

theorem actualDiagonalRelativeThomCross_pairing (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    (actualDiagonalRelativeThomCross x d n hn D6 A B).hom
      (((relQ (tubeDiagonalPair D6.tube)).iCycles 8).hom D6.product_support_cycle) =
      originalIntersectionPairing x d n hn A B :=
  (actualDiagonalRelativeThomCross_cycle_readback x d n hn D6 A B).trans
    (actualRadialThomCross_pairing x d n hn D6 A B)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
