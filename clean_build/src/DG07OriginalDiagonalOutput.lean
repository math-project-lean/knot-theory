import DG07SupportedInverseCochains
import DG07ClosedEvaluation

/-! Precisely typed incoming DG06 data on the original closed double.
The data supplies its chosen relative Thom cocycle and supported product
fundamental representative, their actual AW cap, and the DG06 projection
normalization. It contains no scalar cup, cross or intersection comparison.
The resulting four-cycle is computed by the original cap, not supplied as
an arbitrary four-chain. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap PD07Reentry1056 SC20Actual SC22 SC24

def tubeFirst {Y : TopCat.{0}} (T : Set (Y × Y)) : TopCat.of T ⟶ Y :=
  TopCat.ofHom ⟨fun p => p.val.1, continuous_fst.comp continuous_subtype_val⟩

def tubeSecond {Y : TopCat.{0}} (T : Set (Y × Y)) : TopCat.of T ⟶ Y :=
  TopCat.ofHom ⟨fun p => p.val.2, continuous_snd.comp continuous_subtype_val⟩

def tubeDiagonalPair {Y : TopCat.{0}} (T : Set (Y × Y)) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of T) (fun p => p.val.1 ≠ p.val.2)

def tubePairMap {Y : TopCat.{0}} (T : Set (Y × Y)) :
    TopCat.toSSet.obj (TopCat.of T) ⟶ productSSet (TopCat.toSSet.obj Y) where
  app m := TypeCat.ofHom (fun s =>
    ((TopCat.toSSet.map (tubeFirst T)).app m s, (TopCat.toSSet.map (tubeSecond T)).app m s))
  naturality _ _ f := by
    ext s
    apply Prod.ext
    · exact ConcreteCategory.congr_hom ((TopCat.toSSet.map (tubeFirst T)).naturality f) s
    · exact ConcreteCategory.congr_hom ((TopCat.toSSet.map (tubeSecond T)).naturality f) s

def tubeThomCap {Y : TopCat.{0}} (T : Set (Y × Y))
    (tau : (dualQ (tubeDiagonalPair T)).X 4) (c8 : (awQChains (TopCat.of T)).X 8) :
    (awQChains (TopCat.of T)).X 4 :=
  (rationalAWChains (TopCat.of T) 4 4 (pairπ (tubeDiagonalPair T) 4 ≫ tau)).hom c8

theorem projectedCycle_closed {X Y : TopCat.{0}} (f : X ⟶ Y)
    (z : (awQChains X).X 4) (hz : ((awQChains X).d 4 3).hom z = 0) :
    ((awQChains Y).d 4 3).hom (((qPush f).f 4).hom z) = 0 := by
  have h := ConcreteCategory.congr_hom ((qPush f).comm 4 3) z
  change ((awQChains Y).d 4 3).hom (((qPush f).f 4).hom z) =
    ((qPush f).f 3).hom (((awQChains X).d 4 3).hom z) at h
  rw [hz, map_zero] at h
  exact h

/-- This is the named DG06 supplier boundary. All carriers, projections,
relative support quotients, cap operations and the target normalized class
are fixed. In particular there is no free hPD or hPairing field. -/
structure DiagonalCapOutput (Y : TopCat.{0}) (F : (awQChains Y).homology 4) where
  tube : Set (Y × Y)
  tube_open : IsOpen tube
  diagonal_mem : ∀ p : Y, (p,p) ∈ tube
  normal_path : TopCat.Homotopy (tubeFirst tube) (tubeSecond tube)
  thom : (dualQ (tubeDiagonalPair tube)).X 4
  thom_closed : ((dualQ (tubeDiagonalPair tube)).d 4 5).hom thom = 0
  product_support_cycle : (relQ (tubeDiagonalPair tube)).cycles 8
  product_representative : (awQChains (TopCat.of tube)).X 8
  product_readback : (pairπ (tubeDiagonalPair tube) 8).hom product_representative =
    ((relQ (tubeDiagonalPair tube)).iCycles 8).hom product_support_cycle
  cap_closed : ((awQChains (TopCat.of tube)).d 4 3).hom
    (tubeThomCap tube thom product_representative) = 0
  projection_normalization : Absolute.relCy4 Y
    (((qPush (tubeFirst tube)).f 4).hom (tubeThomCap tube thom product_representative))
    (projectedCycle_closed (tubeFirst tube) _ cap_closed) =
      F
  radial_support : ∀ (C : CompactSupportIndex Y),
    ∃ Z : CompactSupportIndex (TopCat.of (Y × Y)),
      (fun p : Y => (p,p)) '' C.val ⊆ interior Z.val ∧ Z.val ⊆ tube

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- The cap/projection part of the incoming DG06 output, specialized to
the literal original double and its fixed PD11 fundamental class. The final
receiver adds independent original Thom and product-class normalizations. -/
abbrev OriginalDG06DiagonalOutput :=
  DiagonalCapOutput (doubleTop x d n hn) (PD11.originalDoubleFundamentalClass x d n hn)

def originalPairSupport (A B : OriginalH2 x d n hn) :
    CompactSupportIndex (doubleTop x d n hn) :=
  ⟨(originalPhysicalSupport x d n hn A).val ∪ (originalPhysicalSupport x d n hn B).val,
    (originalPhysicalSupport x d n hn A).property.union
      (originalPhysicalSupport x d n hn B).property⟩

theorem originalPairSupport_left (A B : OriginalH2 x d n hn) :
    (originalPhysicalSupport x d n hn A).val ⊆ (originalPairSupport x d n hn A B).val :=
  Set.subset_union_left

theorem originalPairSupport_right (A B : OriginalH2 x d n hn) :
    (originalPhysicalSupport x d n hn B).val ⊆ (originalPairSupport x d n hn A B).val :=
  Set.subset_union_right

theorem originalPairSupport_product (A B : OriginalH2 x d n hn) :
    (originalPhysicalSupport x d n hn A).val ×ˢ (originalPhysicalSupport x d n hn B).val ⊆
      (originalPairSupport x d n hn A B).val ×ˢ (originalPairSupport x d n hn A B).val :=
  Set.prod_mono (originalPairSupport_left x d n hn A B) (originalPairSupport_right x d n hn A B)

def originalDiagonalSupport (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    CompactSupportIndex (TopCat.of (doubleTop x d n hn × doubleTop x d n hn)) :=
  Classical.choose (D6.radial_support (originalPairSupport x d n hn A B))

theorem originalDiagonalSupport_spec (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    (fun p : doubleTop x d n hn => (p,p)) '' (originalPairSupport x d n hn A B).val ⊆
        interior (originalDiagonalSupport x d n hn D6 A B).val ∧
      (originalDiagonalSupport x d n hn D6 A B).val ⊆ D6.tube :=
  Classical.choose_spec (D6.radial_support (originalPairSupport x d n hn A B))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
