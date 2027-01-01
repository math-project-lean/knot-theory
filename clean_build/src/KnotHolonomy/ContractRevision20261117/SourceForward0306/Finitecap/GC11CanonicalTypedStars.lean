import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11TypedPositiveCoordinate
noncomputable section
set_option autoImplicit false
open Set Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
open GC02 GC03 GC05 GC07
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [CompactSpace Y] [T2Space Y]
theorem canonical_typed_positive_stars {m : ℕ} {L : E ≃L[ℝ] Coord m} {G : FibreTensor (M:=Y) 𝓘(ℝ,E)}
    {F N C : Set Y} {h : Y → ℝ} {R : Y → E →L[ℝ] E} {s : Y → Y → ℝ}
    (D : GC11Data L G F N C h R s) (sm : ChartSmoothTensorOn 𝓘(ℝ,E) G univ)
    (sym : ∀ q u v,G q u v = G q v u) (pos : ∀ q v,v ≠ 0 → 0 < G q v v) (rn : ∀ p,(R p).det ≠ 0)
    (K : Set Y) (kc : IsCompact K) (kf : K ⊆ F) (U V : K → Set Y)
    (uo : ∀ p,IsOpen (U p)) (vo : ∀ p,IsOpen (V p)) (pt : ∀ p : K,p.val ∈ U p ∩ V p) :
    ∃ (P : (p : K) → ClosedNativePatch 𝓘(ℝ,E) G (ordinaryManifoldChart L p.val) p.val) (a : Finset K),
      (∀ p : K,p.val ∈ (P p).inside ∧ (P p).carrier ⊆ U p ∩ V p) ∧
      K ⊆ interior (⋃ p ∈ a,(P p).carrier) ∧ IsCompact (⋃ p ∈ a,(P p).carrier) ∧
      ∀ T : Set Y, T = F ∨ T = N → ∀ J : Set K, ∀ j ∈ J, let Z := (⋂ k ∈ J,(P k).carrier) ∩ T
      ∀ q ∈ Z,
        let e := ordinaryManifoldChart L j.val
        let A := fderiv ℝ (fun v : Coord m => ((P j).B.chart (e.chart q,v)).2) 0
        let H := fun u : E => R j.val (L.symm (A (normalLog (P j).B (e.chart q) (L u))))
        ∃ Φ : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) Y E ∞, Z ⊆ Φ.source ∧
          (∀ y,Φ y = H (chartAt E j.val y)) ∧ StarConvex ℝ 0 (Φ '' Z) ∧
          ∀ y ∈ Z, 0 < (fderiv ℝ H (chartAt E j.val y)).det * s j.val y := by
  obtain ⟨P,a,fit,ki,cp,cl⟩ := D.finite_closed_common_signed K kc kf U V uo vo pt
  refine ⟨P,a,fit,ki,cp,?_⟩
  intro T cut J j hj
  dsimp only
  intro q hq
  let Z := (⋂ k ∈ J,(P k).carrier) ∩ T
  have sub : Z ⊆ (P j).carrier := fun y hy => mem_iInter₂.mp hy.1 j hj
  have qq := sub hq
  have allStar : StarConvex ℝ 0 ((P j).coord q '' (P j).carrier) := by
    intro z hz α β hα hβ hab
    obtain ⟨y,hy,rfl⟩ := hz
    have ht : β ∈ Icc (0:ℝ) 1 := ⟨hβ,by linarith⟩
    have g := (P j).curve_laws sm sym pos q y qq hy
    exact ⟨(P j).curve q y β,g.2.2.2.1 ht,by rw [g.2.2.2.2 β ht,smul_zero,zero_add]⟩
  obtain ⟨Φ,source,hΦ,_,_⟩ := typed_positive_chart G sm sym pos L j.val (P j) (P j).carrier
    Subset.rfl q qq allStar (R j.val) (fun _ => (R j.val).det)
    (fun _ _ => mul_self_pos.mpr (rn j.val))
  have hh := cl T cut J j hj q hq
  refine ⟨Φ,sub.trans source,hΦ,?_,hh.2⟩
  rw [show (⇑Φ) = _ from funext hΦ]
  exact hh.1
#print axioms canonical_typed_positive_stars
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
