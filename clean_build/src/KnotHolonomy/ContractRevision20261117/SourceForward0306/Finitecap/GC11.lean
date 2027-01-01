import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11SignedClosedIntersections
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11SignedNormalizedStar
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG06CalibratedPhysicalProduct
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11RelativePhysicalHull
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open GC02 GC03 GC07
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [CompactSpace Y] [T2Space Y]

namespace GC11
def positiveCompactRefinement {m : ℕ} (L : E ≃L[ℝ] Coord m) (G : FibreTensor (M:=Y) 𝓘(ℝ,E))
    (F N : Set Y) (R : Y → E →L[ℝ] E) (sgn : Y → Y → ℝ) : Prop :=
  ∀ (K : Set Y), IsCompact K → K ⊆ F → ∀ U V : K → Set Y,
    (∀ p,IsOpen (U p)) → (∀ p,IsOpen (V p)) → (∀ p : K,p.val ∈ U p ∩ V p) →
    ∃ (P : (p : K) → ClosedNativePatch 𝓘(ℝ,E) G (ordinaryManifoldChart L p.val) p.val) (a : Finset K),
      (∀ p : K,p.val ∈ (P p).inside ∧ (P p).carrier ⊆ U p ∩ V p) ∧
      K ⊆ interior (⋃ p ∈ a,(P p).carrier) ∧ IsCompact (⋃ p ∈ a,(P p).carrier) ∧
      ∀ T : Set Y, T = F ∨ T = N → ∀ J : Set K, ∀ j ∈ J, let Z := (⋂ k ∈ J,(P k).carrier) ∩ T
      ∀ q ∈ Z,
        let e := ordinaryManifoldChart L j.val
        let A := fderiv ℝ (fun v : Coord m => ((P j).B.chart (e.chart q,v)).2) 0
        let H := fun u : E => R j.val (L.symm (A (normalLog (P j).B (e.chart q) (L u))))
        StarConvex ℝ 0 ((fun y => H (chartAt E j.val y)) '' Z) ∧
        ∀ y ∈ Z,0 < (fderiv ℝ H (chartAt E j.val y)).det * sgn j.val y

def positiveProductRefinement (L : E ≃L[ℝ] Coord 4) (G : FibreTensor (M:=Y) 𝓘(ℝ,E))
    (R : Y → E →L[ℝ] E) (s : Y → Y → ℝ) : Prop :=
  ∀ (K O : Set (Y × Y)), IsCompact K → IsOpen O → K ⊆ O →
    ∃ (A : (p : K) → ClosedNativePatch 𝓘(ℝ,E) G (ordinaryManifoldChart L p.val.1) p.val.1)
      (B : (p : K) → ClosedNativePatch 𝓘(ℝ,E) G (ordinaryManifoldChart L p.val.2) p.val.2) (a : Finset K),
      (∀ p : K,p.val ∈ (A p).inside ×ˢ (B p).inside ∧ (A p).carrier ×ˢ (B p).carrier ⊆ O) ∧
      (let C := ⋃ p ∈ a,(A p).carrier ×ˢ (B p).carrier
       K ⊆ interior C ∧ IsCompact C ∧ closure C ⊆ O) ∧
      ∀ J : Set K, ∀ j ∈ J, let Z := ⋂ p ∈ J,(A p).carrier ×ˢ (B p).carrier
      ∀ x ∈ Z, let f := productFactorCoordinate L (A j) x.1 (R j.val.1)
               let g := productFactorCoordinate L (B j) x.2 (R j.val.2)
               let c := fun z : Y × Y => (chartAt E j.val.1 z.1,chartAt E j.val.2 z.2)
               StarConvex ℝ 0 ((fun z => productModelEight L (Prod.map f g (c z))) '' Z) ∧
               ∀ z ∈ Z,0 < (fderiv ℝ (Prod.map f g) (c z)).det * (s j.val.1 z.1 * s j.val.2 z.2)
end GC11

/-- The compact-piece supplier on the actual ordinary manifold, with the
original F/open M cut, actual orientation calibration and dimension. The two
neighborhoods at each center encode simultaneous common refinements. -/
structure GC11Data {m : ℕ} (L : E ≃L[ℝ] Coord m) (G : FibreTensor (M:=Y) 𝓘(ℝ,E))
    (F N collar : Set Y) (height : Y → ℝ) (R : Y → E →L[ℝ] E) (sgn : Y → Y → ℝ) : Prop where
  finite_closed_common_signed : GC11.positiveCompactRefinement L G F N R sgn
  surface_empty : m=2 → F=univ ∧ N=univ ∧ collar=∅ ∧ height=(fun _ => 0)
  product_eight : m=4 → ∀ L4 : E ≃L[ℝ] Coord 4, GC11.positiveProductRefinement L4 G R sgn

namespace GC11
/-- Bounded native constructor. Geometry and orientation primitives in this
internal lemma are bound to original suppliers by the physical specializations;
no convex set, chosen cover, closed-star chart or product piece is an input. -/
theorem buildGC11 {m : ℕ} (L : E ≃L[ℝ] Coord m) (G : FibreTensor (M:=Y) 𝓘(ℝ,E))
    (sm : ChartSmoothTensorOn 𝓘(ℝ,E) G univ) (sym : ∀ q u v,G q u v = G q v u)
    (pos : ∀ q v,v ≠ 0 → 0 < G q v v)
    {F N C : Set Y} {height : Y → ℝ} (D : GC07Data 𝓘(ℝ,E) m G F N C height)
    (surface : m=2 → F=univ ∧ N=univ ∧ C=∅ ∧ height=(fun _ => 0))
    (V : Y → Set Y) (vo : ∀ p,IsOpen (V p)) (vp : ∀ p,p ∈ V p)
    (R : Y → E →L[ℝ] E) (s : Y → Y → ℝ) (rc : ∀ p,∀ y ∈ V p,0 < (R p).det * s p y) :
    GC11Data L G F N C height R s := by
  refine ⟨?_,surface,?_⟩
  · intro K kc kf U W uo wo pt
    let e := ordinaryManifoldChart (M:=Y) L
    obtain ⟨P,a,fit,ki,cp,cl⟩ := different_centers_signed_closed_star 𝓘(ℝ,E) G sm sym pos D K kc kf
      (fun p => e p.val) (fun p => ordinaryManifoldChart_center L p.val)
      (fun p => (U p ∩ W p) ∩ V p.val) (fun p => ((uo p).inter (wo p)).inter (vo _))
      (fun p => ⟨pt p,vp p.val⟩)
    refine ⟨P,a,fun p => ⟨(fit p).1, fun y hy => ((fit p).2 hy).1⟩,ki,cp,?_⟩
    intro T cut J j hj
    dsimp only
    intro q hq
    let Z := (⋂ i ∈ J,(P i).carrier) ∩ T
    have sub : Z ⊆ (P j).carrier := fun y hy => mem_iInter₂.mp hy.1 j hj
    exact signed_normalized_physical_chart G sm sym pos L j.val (P j) Z sub q hq
      (cl T cut J j hj q hq) (R j.val) (s j.val) (fun y hy => rc _ y (((fit j).2 (sub hy)).2))
  · intro _ L4 K O kc oo ko
    exact eight_calibrated_physical_support G sm sym pos L4 K O kc oo ko V vo vp R s rc
#print axioms buildGC11
end GC11
end KnotHolonomy.ContractRevision20261117.SourceForward0306
