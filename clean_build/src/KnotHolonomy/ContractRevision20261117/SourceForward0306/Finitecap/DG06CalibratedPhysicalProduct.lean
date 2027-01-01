import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG06PositiveProductCoordinate
noncomputable section
set_option autoImplicit false
open Set Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
open GC02 GC03 GC07
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [CompactSpace Y] [T2Space Y]
def productFactorCoordinate {G : FibreTensor (M:=Y) 𝓘(ℝ,E)} (L : E ≃L[ℝ] Coord 4) {p : Y}
    (P : ClosedNativePatch 𝓘(ℝ,E) G (ordinaryManifoldChart L p) p) (x : Y) (R : E →L[ℝ] E) (u : E) : E :=
  let e := ordinaryManifoldChart L p
  let A := fderiv ℝ (fun v : Coord 4 => (P.B.chart (e.chart x,v)).2) 0
  R (L.symm (A (normalLog P.B (e.chart x) (L u))))
def productModelEight (L : E ≃L[ℝ] Coord 4) : (E × E) ≃L[ℝ] Coord 8 :=
  (L.prodCongr L).trans eightCoordinates

theorem eight_calibrated_physical_support (G : FibreTensor (M:=Y) 𝓘(ℝ,E))
    (sm : ChartSmoothTensorOn 𝓘(ℝ,E) G univ) (sym : ∀ q u v,G q u v = G q v u)
    (pos : ∀ q v,v ≠ 0 → 0 < G q v v) (L : E ≃L[ℝ] Coord 4)
    (K O : Set (Y × Y)) (kc : IsCompact K) (oo : IsOpen O) (ko : K ⊆ O)
    (V : Y → Set Y) (vo : ∀ p,IsOpen (V p)) (vp : ∀ p,p ∈ V p)
    (R : Y → E →L[ℝ] E) (s : Y → Y → ℝ) (rc : ∀ p,∀ y ∈ V p,0 < (R p).det * s p y) :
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
               ∀ z ∈ Z,0 < (fderiv ℝ (Prod.map f g) (c z)).det * (s j.val.1 z.1 * s j.val.2 z.2) := by
  classical
  obtain ⟨A,B,a,pp,co,st⟩ := eight_factor_stars_in_windows 𝓘(ℝ,E) G sm sym pos (ordinaryManifoldChart L)
    (ordinaryManifoldChart_center L) K O kc oo ko (fun p => V p.val.1) (fun p => V p.val.2)
    (fun _ => vo _) (fun _ => vo _) (fun _ => vp _) (fun _ => vp _)
  refine ⟨A,B,a,fun p => ⟨(pp p).1,(pp p).2.1⟩,co,?_⟩
  intro J j hj
  dsimp only
  let S := ⋂ i ∈ J,(A i).carrier
  let T := ⋂ i ∈ J,(B i).carrier
  let Z := ⋂ i ∈ J,(A i).carrier ×ˢ (B i).carrier
  have ze : Z = S ×ˢ T := rectangle_iInter _ _ _
  intro x hx
  have xx : x ∈ S ×ˢ T := ze ▸ hx
  have ab := st J j hj x hx
  have sa : S ⊆ (A j).carrier := fun _ h => mem_iInter₂.mp h j hj
  have sb : T ⊆ (B j).carrier := fun _ h => mem_iInter₂.mp h j hj
  have aa := signed_normalized_physical_chart G sm sym pos L j.val.1 (A j) S sa x.1 xx.1 ab.1
    (R j.val.1) (s j.val.1) (fun y hy => rc _ y ((pp j).2.2.1 (sa hy)))
  have bb := signed_normalized_physical_chart G sm sym pos L j.val.2 (B j) T sb x.2 xx.2 ab.2
    (R j.val.2) (s j.val.2) (fun y hy => rc _ y ((pp j).2.2.2 (sb hy)))
  constructor
  · have hh := product_star_in_eight (productModelEight L) S T _ _ aa.1 bb.1
    rw [← ze] at hh
    exact hh
  · intro z hz
    have zz : z ∈ S ×ˢ T := ze ▸ hz
    exact positive_product_jacobian _ _ _ _ _ _ (aa.2 z.1 zz.1) (bb.2 z.2 zz.2)
#print axioms eight_calibrated_physical_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
