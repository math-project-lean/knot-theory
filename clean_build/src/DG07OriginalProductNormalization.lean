import DG07OriginalPositiveCharts

/-! The original positive product-support class, with independent literal
mu8 normalization. Its point charts are products of the SAME positive
four-charts retained with PD11's original double class. No cap or scalar
pairing identity occurs in this normalization predicate. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap

def originalPositiveProductCoordinates : (PD04.V 4 × PD04.V 4) ≃L[ℝ] PD04.V 8 :=
  (GC11.productModelEight (EuclideanSpace.equiv (Fin 4) ℝ)).trans
    (EuclideanSpace.equiv (Fin 8) ℝ).symm

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance dg07PositiveProductT2 : T2Space (doubleTop x d n hn) :=
  GC01.actualAuxiliaryDouble_hausdorff x d n hn

def originalPositiveProductChart (p : doubleTop x d n hn × doubleTop x d n hn) :
    OpenPartialHomeomorph (doubleTop x d n hn × doubleTop x d n hn) (PD04.V 8) :=
  PD05.convertChartModel originalPositiveProductCoordinates
    ((originalPositiveChart x d n hn p.1).prod (originalPositiveChart x d n hn p.2))

theorem originalPositiveProductChart_mem (p : doubleTop x d n hn × doubleTop x d n hn) :
    p ∈ (originalPositiveProductChart x d n hn p).source := by
  change p ∈ (((originalPositiveChart x d n hn p.1).prod
    (originalPositiveChart x d n hn p.2)).trans
      originalPositiveProductCoordinates.toHomeomorph.toOpenPartialHomeomorph).source
  exact ⟨⟨originalPositiveChart_mem x d n hn p.1,
    originalPositiveChart_mem x d n hn p.2⟩,mem_univ _⟩

def originalProductDiagonalPair (T : Set (doubleTop x d n hn × doubleTop x d n hn)) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of T) {p : T | p.val.1 ≠ p.val.2}

def originalProductPointInclusion (T : Set (doubleTop x d n hn × doubleTop x d n hn)) :
    C(T,doubleTop x d n hn × doubleTop x d n hn) := ⟨Subtype.val,continuous_subtype_val⟩

theorem originalProductPointInclusion_maps
    (T : Set (doubleTop x d n hn × doubleTop x d n hn)) (p : doubleTop x d n hn) :
    MapsTo (⇑(originalProductPointInclusion x d n hn T))
      {q : T | q.val.1 ≠ q.val.2} ({(p,p)}ᶜ : Set (doubleTop x d n hn × doubleTop x d n hn)) := by
  intro q hq he
  have h : q.val = (p,p) := mem_singleton_iff.mp he
  exact hq ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)

def originalProductPointRestriction
    (T : Set (doubleTop x d n hn × doubleTop x d n hn)) (p : doubleTop x d n hn) :
    (relQ (originalProductDiagonalPair x d n hn T)).homology 8 →ₗ[ℚ]
      PD05.supportH 8 ({(p,p)} : Set (doubleTop x d n hn × doubleTop x d n hn)) :=
  ((TopPair.singularHomologyFunctor coeff 8).map
    (subsetMap (originalProductPointInclusion x d n hn T)
      (originalProductPointInclusion_maps x d n hn T p))).hom

/-- Precisely normalized DG06 product class on its actual relative support
pair. The local right side is fixed by the original positive PD11 charts
and literal retained eight-cube; it cannot be rescaled with the Thom class. -/
structure OriginalPositiveProductClass
    (T : Set (doubleTop x d n hn × doubleTop x d n hn))
    (Z : (relQ (originalProductDiagonalPair x d n hn T)).homology 8) : Prop where
  original_mu8 : ∀ p : doubleTop x d n hn,
    originalProductPointRestriction x d n hn T p Z =
      PD05.primitivePointOrientation 8 PD04.literalEightClass
        (originalPositiveProductChart x d n hn) (originalPositiveProductChart_mem x d n hn) (p,p)

theorem originalEightPointOrientation_ne_zero
    {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (a : Y → OpenPartialHomeomorph Y (PD04.V 8)) (ac : ∀ p, p ∈ (a p).source) (p : Y) :
    PD05.primitivePointOrientation 8 PD04.literalEightClass a ac p ≠ 0 := by
  let A := PD05.actualPhysicalChartNormalizingIso 8 (a p) p (ac p)
  obtain ⟨cal,hcal,_⟩ := PD04.eight_true_local_calibration
  intro hz
  have hq : (integerToRationalRelativeH ({p}ᶜ) 8).hom
      (A.inv.hom PD04.literalEightClass) = 0 := hz
  obtain ⟨m,hm,hv⟩ := (PD04.actual_relative_integer_to_rational ({p}ᶜ) 8).2 _ hq
  have hh := congrArg (fun z => cal (A.hom.hom z)) hv
  simp only [map_nsmul,map_zero] at hh
  have hi : A.hom.hom (A.inv.hom PD04.literalEightClass) = PD04.literalEightClass :=
    ConcreteCategory.congr_hom A.inv_hom_id PD04.literalEightClass
  rw [hi,hcal] at hh
  have hm0 : (m : ℤ) = 0 := by simpa only [nsmul_eq_mul,mul_one] using hh
  omega

theorem OriginalPositiveProductClass.nonzero
    {T : Set (doubleTop x d n hn × doubleTop x d n hn)}
    {Z : (relQ (originalProductDiagonalPair x d n hn T)).homology 8}
    (hZ : OriginalPositiveProductClass x d n hn T Z) (p : doubleTop x d n hn) : Z ≠ 0 := by
  intro hz
  have h := hZ.original_mu8 p
  rw [hz,map_zero] at h
  exact originalEightPointOrientation_ne_zero (originalPositiveProductChart x d n hn)
    (originalPositiveProductChart_mem x d n hn) (p,p) h.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
