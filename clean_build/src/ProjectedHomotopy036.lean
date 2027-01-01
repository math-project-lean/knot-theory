import FoldedBall036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set
open Function
open Filter
open Topology
open CategoryTheory
open CategoryTheory.Limits
open scoped Topology Simplicial ContDiff unitInterval
namespace Knot036.Chains
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}

private theorem smaller_neighborhood [RegularSpace M] (p : M) (U : Set M)
    (hU : U ∈ 𝓝 p) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ closure W ⊆ U := by
  obtain ⟨K, hpK, hK, hKU⟩ := exists_mem_nhds_isClosed_subset hU
  exact ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.mpr hpK,
    (closure_minimal interior_subset hK).trans hKU⟩

theorem projected_homotopy [T2Space M] [CompactSpace M]
    (L : isLinearAtlas N) (i : N.Chart) (a : N.Model) (ha : a ∈ N.domain i)
    (V : Set M) (hv : IsOpen V) (hva : N.projection i a ∈ V) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball a r ⊆ N.domain i ∧
      N.projection i '' Metric.ball a r ⊆ V ∧
      ∃ (T : TopCat.of M ⟶ TopCat.of M)
        (H : TopCat.Homotopy (𝟙 (TopCat.of M)) T),
        ∀ x ∈ Metric.ball a r, ∀ t : unitInterval,
          H (t, N.projection i x) =
            N.projection i ((1 - (t : ℝ)) • x + (t : ℝ) • a) := by
  classical
  let U : Set N.Model := N.domain i ∩ (N.projection i) ⁻¹' V
  have hU : IsOpen U :=
    (N.projection_continuous i).isOpen_inter_preimage (N.domain_open i) hv
  obtain ⟨R, hR, hBU, hFold⟩ := folded_ball L i a ha U hU ⟨ha, hva⟩
  let B : Set N.Model := Metric.ball a R
  have hB : IsOpen B := Metric.isOpen_ball
  have hBa : a ∈ B := Metric.mem_ball_self hR
  have hBD : B ⊆ N.domain i := fun _ hx => (hBU hx).1
  let P : Set M := N.projection i '' B
  have hP : IsOpen P := N.projection_open i B hB hBD
  have hPV : P ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hBU hx).2.2
  let p : M := N.projection i a
  have hpP : p ∈ P := ⟨a, hBa, rfl⟩
  let q (x : B) : P := ⟨N.projection i x.val, ⟨x.val, x.property, rfl⟩⟩
  have hqSurj : Surjective q := by
    intro y
    obtain ⟨x, hx, he⟩ := y.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  have hqCont : Continuous q :=
    ((N.projection_continuous i).mono hBD).domRestrict.subtype_mk _
  have hqOpen : IsOpenMap q := by
    have hOpen : IsOpenMap (fun x : B => N.projection i x.val) := by
      intro s hs
      have hsOpen : IsOpen (Subtype.val '' s) := hB.isOpenMap_subtype_val s hs
      have hsDom : (Subtype.val '' s) ⊆ N.domain i := by
        rintro _ ⟨x, _, rfl⟩
        exact hBD x.property
      have hImage := N.projection_open i (Subtype.val '' s) hsOpen hsDom
      rw [Set.image_image] at hImage
      exact hImage
    exact hOpen.subtype_mk _
  let radial (u : unitInterval × B) : N.Model :=
    (1 - (u.1 : ℝ)) • u.2.val + (u.1 : ℝ) • a
  have hRadial : Continuous radial := by
    have hTime : Continuous (fun u : unitInterval × B => (u.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hPoint : Continuous (fun u : unitInterval × B => u.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub hTime).smul hPoint).add (hTime.smul continuous_const)
  have hRadialB (u : unitInterval × B) : radial u ∈ B :=
    convex_ball a R u.2.property hBa (sub_nonneg.mpr u.1.property.2)
      u.1.property.1 (sub_add_cancel 1 (u.1 : ℝ))
  let f (u : unitInterval × B) : M := N.projection i (radial u)
  have hf : Continuous f :=
    (N.projection_continuous i).comp_continuous hRadial (fun u => hBD (hRadialB u))
  let rep (y : P) : B := Classical.choose (hqSurj y)
  have hRep (y : P) : q (rep y) = y := Classical.choose_spec (hqSurj y)
  let F (u : unitInterval × P) : M := f (u.1, rep u.2)
  have hFRead (t : unitInterval) (x : B) : F (t, q x) = f (t, x) := by
    have hEq : N.projection i (rep (q x)).val = N.projection i x.val :=
      congrArg Subtype.val (hRep (q x))
    exact hFold _ (rep (q x)).property _ x.property hEq t t.property.1 t.property.2
  let Q : unitInterval × B → unitInterval × P := Prod.map id q
  have hQSurj : Surjective Q := by
    rintro ⟨t, y⟩
    obtain ⟨x, hx⟩ := hqSurj y
    exact ⟨(t, x), Prod.ext rfl hx⟩
  have hIdOpen : IsOpenMap (id : unitInterval → unitInterval) :=
    fun s hs => by simpa only [Set.image_id] using hs
  have hQ : Topology.IsQuotientMap Q :=
    (hIdOpen.prodMap hqOpen).isQuotientMap (continuous_id.prodMap hqCont) hQSurj
  have hF : Continuous F := hQ.continuous_iff.mpr (by
    have hComp : F ∘ Q = f := funext (fun u => hFRead u.1 u.2)
    rw [hComp]
    exact hf)
  have hFZero (y : P) : F (0, y) = y.val := by
    obtain ⟨x, rfl⟩ := hqSurj y
    rw [hFRead]
    change N.projection i ((1 - (0 : ℝ)) • x.val + (0 : ℝ) • a) = N.projection i x.val
    simp only [sub_zero, one_smul, zero_smul, add_zero]
  obtain ⟨W, hW, hpW, hWP⟩ := smaller_neighborhood p P (hP.mem_nhds hpP)
  obtain ⟨W₁, hW₁, hpW₁, hW₁W⟩ := smaller_neighborhood p W (hW.mem_nhds hpW)
  have hDisjoint : Disjoint Wᶜ (closure W₁) :=
    Set.disjoint_left.mpr (fun _ hz hn => hz (hW₁W hn))
  obtain ⟨b, hbOff, hbOn, hbRange⟩ :=
    exists_continuous_zero_one_of_isClosed hW.isClosed_compl isClosed_closure hDisjoint
  let clock (u : unitInterval × M) : unitInterval :=
    ⟨b u.2 * (u.1 : ℝ),
      mul_nonneg (hbRange u.2).1 u.1.property.1,
      mul_le_one₀ (hbRange u.2).2 u.1.property.1 u.1.property.2⟩
  have hClock : Continuous clock :=
    ((b.continuous.comp continuous_snd).mul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  let G (u : unitInterval × M) : M :=
    if hy : u.2 ∈ P then F (clock u, ⟨u.2, hy⟩) else u.2
  let S : Set (unitInterval × M) := Prod.snd ⁻¹' P
  let S₀ : Set (unitInterval × M) := Prod.snd ⁻¹' (closure W)ᶜ
  have hS : IsOpen S := hP.preimage continuous_snd
  have hS₀ : IsOpen S₀ := isClosed_closure.isOpen_compl.preimage continuous_snd
  have hGS : ContinuousOn G S := by
    let point (u : S) : P := ⟨u.val.2, u.property⟩
    have hPoint : Continuous point :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have hLocal : Continuous (fun u : S => F (clock u.val, point u)) :=
      hF.comp ((hClock.comp continuous_subtype_val).prodMk hPoint)
    have hRead : S.domRestrict G = (fun u : S => F (clock u.val, point u)) := by
      funext u
      change G u.val = F (clock u.val, point u)
      exact dif_pos u.property
    apply continuousOn_iff_continuous_domRestrict.mpr
    rw [hRead]
    exact hLocal
  have hGS₀ : ContinuousOn G S₀ := by
    refine continuous_snd.continuousOn.congr (fun u hu₀ => ?_)
    by_cases huP : u.2 ∈ P
    · have hb₀ : b u.2 = 0 := hbOff (fun hIn => hu₀ (subset_closure hIn))
      have hc₀ : clock u = 0 := Subtype.ext (by change b u.2 * (u.1 : ℝ) = 0; rw [hb₀, zero_mul])
      simp only [G, dif_pos huP, hc₀, hFZero]
    · exact dif_neg huP
  have hCover : S ∪ S₀ = univ := by
    apply Set.eq_univ_of_forall
    intro u
    by_cases huP : u.2 ∈ P
    · exact Or.inl huP
    · exact Or.inr (fun hIn => huP (hWP hIn))
  have hG : Continuous G := by
    apply continuousOn_univ.mp
    rw [← hCover]
    exact hGS.union_of_isOpen hGS₀ hS hS₀
  have hGZero (y : M) : G (0, y) = y := by
    by_cases hy : y ∈ P
    · have hc₀ : clock (0, y) = 0 := Subtype.ext (mul_zero (b y))
      simp only [G, dif_pos hy, hc₀, hFZero]
    · exact dif_neg hy
  let T : TopCat.of M ⟶ TopCat.of M :=
    TopCat.ofHom ⟨fun y => G (1, y), hG.comp (continuous_const.prodMk continuous_id)⟩
  let H : TopCat.Homotopy (𝟙 (TopCat.of M)) T := {
    toFun := G
    continuous_toFun := hG
    map_zero_left := hGZero
    map_one_left := fun _ => rfl }
  have hBOpen : IsOpen (B ∩ (N.projection i) ⁻¹' W₁) :=
    ((N.projection_continuous i).mono hBD).isOpen_inter_preimage hB hW₁
  obtain ⟨r, hr, hSmall⟩ :=
    Metric.mem_nhds_iff.mp (hBOpen.mem_nhds ⟨hBa, hpW₁⟩)
  refine ⟨r, hr, (fun _ hx => hBD (hSmall hx).1), ?_, T, H, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hPV ⟨x, (hSmall hx).1, rfl⟩
  · intro x hx t
    let x' : B := ⟨x, (hSmall hx).1⟩
    have hxP : N.projection i x ∈ P := (q x').property
    have hb₁ : b (N.projection i x) = 1 := hbOn (subset_closure (hSmall hx).2)
    have hc₁ : clock (t, N.projection i x) = t := Subtype.ext (by
      change b (N.projection i x) * (t : ℝ) = (t : ℝ)
      rw [hb₁, one_mul])
    change G (t, N.projection i x) = _
    simp only [G, dif_pos hxP, hc₁]
    exact hFRead t x'

#print axioms projected_homotopy

end Knot036.Chains
end
