import OX07OriginalForms
import SC24SimplexNaturality

/-! The OX01/OX04 local descent output is read on the literal native lifts.
No multiplicativity, wedge/cup comparison, or scalar pairing is assumed.
Naturality, face compatibility, uniqueness and wedge readback are proved
from the actual lift equation. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
open Set Filter CategoryTheory Convexity
open scoped ContDiff Simplicial Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
open SC24 SC22R1
variable {M : Type} [TopologicalSpace M] (N : NativeAtlasData M)

def NativeAffineReadback (m k : ℕ) (s : (nativeSSet N) _⦋m⦌)
    (a : InvariantForm N k)
    (alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ) : Prop :=
  ∀ i U, IsOpen U → ∀ f : IF01.Coordinates m → N.Model,
    ContDiffOn ℝ ∞ f U → MapsTo f U (N.domain i) →
    (∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ U →
      N.projection i (f y) =
        (TopCat.toSSetObjEquiv (TopCat.of M) (Opposite.op ⦋m⦌) s.val)
          (affineSimplexPoint m y hy)) →
    ∀ z, z ∈ IF01.coordinateSimplex m → z ∈ U →
      alpha z = (a.coefficient i (f z)).compContinuousLinearMap (fderiv ℝ f z)

theorem actual_native_affine_lift (m : ℕ) (s : (nativeSSet N) _⦋m⦌)
    (z : IF01.Coordinates m) (hz : z ∈ IF01.coordinateSimplex m) :
    ∃ i U, IsOpen U ∧ z ∈ U ∧ ∃ f : IF01.Coordinates m → N.Model,
      ContDiffOn ℝ ∞ f U ∧ MapsTo f U (N.domain i) ∧
      ∀ y (hy : y ∈ IF01.coordinateSimplex m), y ∈ U →
        N.projection i (f y) =
          (TopCat.toSSetObjEquiv (TopCat.of M) (Opposite.op ⦋m⦌) s.val)
            (affineSimplexPoint m y hy) := by
  obtain ⟨i,U,hU,hzU,F,hF,hFm,hFv⟩ := s.property (affineSimplexPoint m z hz)
  let V := IF03.toBarycentric m ⁻¹' U
  have hV : IsOpen V := hU.preimage (affineBarycentric_smooth m).continuous
  refine ⟨i,V,hV,hzU,F ∘ IF03.toBarycentric m,
    hF.comp (affineBarycentric_smooth m).contDiffOn (fun _ hy => hy),?_,?_⟩
  · intro y hy
    exact hFm hy
  · intro y hy hyV
    exact hFv (affineSimplexPoint m y hy) hyV

theorem nativeAffineReadback_unique (m k : ℕ) (s : (nativeSSet N) _⦋m⦌)
    (a : InvariantForm N k)
    (alpha beta : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : NativeAffineReadback N m k s a alpha)
    (hb : NativeAffineReadback N m k s a beta) :
    EqOn alpha beta (IF01.coordinateSimplex m) := by
  intro z hz
  obtain ⟨i,U,hU,hzU,f,hf,hfm,hfv⟩ := actual_native_affine_lift N m s z hz
  exact (ha i U hU f hf hfm hfv z hz hzU).trans
    (hb i U hU f hf hfm hfv z hz hzU).symm

/-- Exact separately allocated local descent and unscaled differential
compatibility output of OX01/OX04.  Its coefficients must read back on
EVERY actual local native lift, including lifts over the branch axis. -/
structure OX04Input where
  coefficient : ∀ m k, (nativeSSet N) _⦋m⦌ → InvariantForm N k →
    IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ
  smooth : ∀ m k s a, ContDiffOn ℝ ∞ (coefficient m k s a) (IF01.coordinateSimplex m)
  readback : ∀ m k s a, NativeAffineReadback N m k s a (coefficient m k s a)
  closed : ∀ m k s a, Closed N a → ∀ z, z ∈ interior (IF01.coordinateSimplex m) →
    extDerivWithin (coefficient m k s a) (interior (IF01.coordinateSimplex m)) z = 0

def pullbackCoefficient (I : OX04Input N) (m k : ℕ)
    (s : (nativeSSet N) _⦋m⦌) (a : InvariantForm N k) := I.coefficient m k s a

theorem pullbackCoefficient_smooth (I : OX04Input N) (m k : ℕ)
    (s : (nativeSSet N) _⦋m⦌) (a : InvariantForm N k) :
    ContDiffOn ℝ ∞ (pullbackCoefficient N I m k s a) (IF01.coordinateSimplex m) :=
  I.smooth m k s a

theorem pullbackCoefficient_readback (I : OX04Input N) (m k : ℕ)
    (s : (nativeSSet N) _⦋m⦌) (a : InvariantForm N k) :
    NativeAffineReadback N m k s a (pullbackCoefficient N I m k s a) :=
  I.readback m k s a

theorem pullbackCoefficient_closed (I : OX04Input N) (m k : ℕ)
    (s : (nativeSSet N) _⦋m⦌) (a : InvariantForm N k) (ha : Closed N a)
    (z : IF01.Coordinates m) (hz : z ∈ interior (IF01.coordinateSimplex m)) :
    extDerivWithin (pullbackCoefficient N I m k s a)
      (interior (IF01.coordinateSimplex m)) z = 0 := I.closed m k s a ha z hz

theorem nativeAffineReadback_natural (m r k : ℕ)
    (s : (nativeSSet N) _⦋m⦌) (t : (nativeSSet N) _⦋r⦌)
    (q : IF01.Coordinates r → IF01.Coordinates m) (hq : ContDiff ℝ ∞ q)
    (hqmem : MapsTo q (IF01.coordinateSimplex r) (IF01.coordinateSimplex m))
    (L : IF01.Coordinates r → IF01.Coordinates r →L[ℝ] IF01.Coordinates m)
    (hL : ∀ z, HasFDerivAt q (L z) z)
    (hpoint : ∀ z (hz : z ∈ IF01.coordinateSimplex r),
      (TopCat.toSSetObjEquiv (TopCat.of M) (Opposite.op ⦋r⦌) t.val)
        (affineSimplexPoint r z hz) =
      (TopCat.toSSetObjEquiv (TopCat.of M) (Opposite.op ⦋m⦌) s.val)
        (affineSimplexPoint m (q z) (hqmem hz)))
    (a : InvariantForm N k)
    (alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
    (beta : IF01.Coordinates r → (IF01.Coordinates r) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : NativeAffineReadback N m k s a alpha)
    (hb : NativeAffineReadback N r k t a beta) :
    EqOn beta (fun z => (alpha (q z)).compContinuousLinearMap (L z))
      (IF01.coordinateSimplex r) := by
  intro z hz
  have hqz := hqmem hz
  obtain ⟨i,U,hU,hqzU,f,hf,hfm,hfv⟩ := actual_native_affine_lift N m s (q z) hqz
  let V := q ⁻¹' U
  have hV : IsOpen V := hU.preimage hq.continuous
  have hg : ContDiffOn ℝ ∞ (f ∘ q) V :=
    hf.comp hq.contDiffOn (fun _ hy => hy)
  have hgm : MapsTo (f ∘ q) V (N.domain i) := fun _ hy => hfm hy
  have hgv : ∀ y (hy : y ∈ IF01.coordinateSimplex r), y ∈ V →
      N.projection i ((f ∘ q) y) =
        (TopCat.toSSetObjEquiv (TopCat.of M) (Opposite.op ⦋r⦌) t.val)
          (affineSimplexPoint r y hy) := by
    intro y hy hyV
    rw [hpoint]
    exact hfv (q y) (hqmem hy) hyV
  have hderiv : fderiv ℝ (f ∘ q) z = (fderiv ℝ f (q z)).comp (L z) :=
    ((((hf (q z) hqzU).contDiffAt (hU.mem_nhds hqzU)).differentiableAt
      (by simp)).hasFDerivAt.comp z (hL z)).fderiv
  rw [hb i V hV (f ∘ q) hg hgm hgv z hz hqzU]
  dsimp only
  rw [ha i U hU f hf hfm hfv (q z) hqz hqzU, hderiv]
  rfl

theorem pullbackCoefficient_natural (I : OX04Input N) (m r k : ℕ)
    (f : ⦋r⦌ ⟶ ⦋m⦌) (s : (nativeSSet N) _⦋m⦌) (a : InvariantForm N k) :
    EqOn (pullbackCoefficient N I r k ((nativeSSet N).map f.op s) a)
      (fun z => (pullbackCoefficient N I m k s a (simplexCoordinateMap f z)).compContinuousLinearMap
        (simplexCoordinateDerivative f)) (IF01.coordinateSimplex r) := by
  apply nativeAffineReadback_natural N m r k s ((nativeSSet N).map f.op s)
    (simplexCoordinateMap f) (simplexCoordinateMap_smooth f)
    (fun z hz => simplexCoordinateMap_mem f z hz)
    (fun _ => simplexCoordinateDerivative f) (simplexCoordinateMap_hasFDerivAt f)
    _ a _ _ (I.readback m k s a) (I.readback r k _ a)
  intro z hz
  change (TopCat.toSSetObjEquiv _ _
    ((TopCat.toSSet.obj (TopCat.of M)).map f.op s.val)) (affineSimplexPoint r z hz) = _
  rw [TopCat.toSSetObjEquiv_naturality_apply, SC24.affineSimplexPoint_map]

theorem pullbackCoefficient_face (I : OX04Input N) (k r : ℕ) (i : Fin (k+2))
    (s : (nativeSSet N) _⦋k+1⦌) (a : InvariantForm N r) :
    EqOn (pullbackCoefficient N I k r ((nativeSSet N).map (SimplexCategory.δ i).op s) a)
      (coordinateFacePullback k r i (pullbackCoefficient N I (k+1) r s a))
      (IF01.coordinateSimplex k) := by
  apply nativeAffineReadback_natural N (k+1) k r s
    ((nativeSSet N).map (SimplexCategory.δ i).op s)
    (IF03.coordinateFace k i) (coordinateFace_contDiff k i)
    (fun _ hz => IF03.coordinateFace_mem k i hz)
    (fun _ => IF03.coordinateFaceDerivative k i) (IF03.coordinateFace_hasFDerivAt k i)
    _ a _ _ (I.readback (k+1) r s a) (I.readback k r _ a)
  intro z hz
  change (TopCat.toSSetObjEquiv _ _
    ((TopCat.toSSet.obj (TopCat.of M)).map (SimplexCategory.δ i).op s.val))
    (affineSimplexPoint k z hz) = _
  rw [TopCat.toSSetObjEquiv_naturality_apply, affineSimplexPoint_coface]

theorem nativeAffineReadback_topWedge (m : ℕ) (p : Fin 5)
    (s : (nativeSSet N) _⦋m⦌) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val))
    (alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin p.val]→L[ℝ] ℂ)
    (beta : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin (4-p.val)]→L[ℝ] ℂ)
    (ha : NativeAffineReadback N m p.val s a alpha)
    (hb : NativeAffineReadback N m (4-p.val) s b beta) :
    NativeAffineReadback N m 4 s (topWedgeForm N p a b)
      (fun z => topWedge p (alpha z) (beta z)) := by
  intro i U hU f hf hfm hfv z hz hzU
  exact (congrArg₂ (topWedge p) (ha i U hU f hf hfm hfv z hz hzU)
    (hb i U hU f hf hfm hfv z hz hzU)).trans (topWedge_comp p _ _ _).symm

theorem pullbackCoefficient_topWedge (I : OX04Input N) (m : ℕ) (p : Fin 5)
    (s : (nativeSSet N) _⦋m⦌) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val)) :
    EqOn (pullbackCoefficient N I m 4 s (topWedgeForm N p a b))
      (fun z => topWedge p (pullbackCoefficient N I m p.val s a z)
        (pullbackCoefficient N I m (4-p.val) s b z)) (IF01.coordinateSimplex m) :=
  nativeAffineReadback_unique N m 4 s (topWedgeForm N p a b) _ _
    (I.readback m 4 s (topWedgeForm N p a b))
    (nativeAffineReadback_topWedge N m p s a b _ _
      (I.readback m p.val s a) (I.readback m (4-p.val) s b))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
