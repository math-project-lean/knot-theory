import Pro002V004.OriginalActualBodyHigherAssembly

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open scoped Topology ContDiff Manifold BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 900000

local notation "V" => Model 4
local notation "Twelve" => EuclideanSpace ℝ (Fin 3 × Fin 4)

open private actual_off_axis_source_iff actual_off_axis_source_dense_in_uniformizing_source
  smooth_native_cover_read_is_actual_deck_equivariant
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

namespace KnotHolonomy.ProofExecution20261113.OriginalEverySmoothAxisGermRestoresTheSameNativeTensorAndItsDeckAction

universe u

/- The inverse on the arguments of the one-form is separate from the
inverse on its base point. Neither step uses orthogonality. -/
private def restoreSlots (L : V ≃L[ℝ] V) : Twelve →L[ℝ] CoverOneTensor :=
  (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin 1 => L.symm.toContinuousLinearMap)).comp tensorBodyReturn

private theorem restoreSlots_read
    (L : V ≃L[ℝ] V) (b : CoverOneTensor) :
    restoreSlots L (tensorBodyRead
      (b.compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))) = b := by
  let a := b.compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap)
  change (tensorBodyReturn (tensorBodyRead a)).compContinuousLinearMap
    (fun _ : Fin 1 => L.symm.toContinuousLinearMap) = b
  rw [tensorBodyReturn_read]
  apply ContinuousMultilinearMap.ext
  intro v
  change b (fun i => L (L.symm (v i))) = b v
  exact congrArg b (funext fun i => L.apply_symm_apply (v i))

private def inversePoint (c : V) (L : V ≃L[ℝ] V) (z : V) : V :=
  L.symm (z - c)

private theorem inversePoint_smooth (c : V) (L : V ≃L[ℝ] V) :
    ContDiff ℝ ∞ (inversePoint c L) := by
  have h : ContDiff ℝ ∞ (fun z : V => z - c) :=
    contDiff_id.sub contDiff_const
  exact L.symm.toContinuousLinearMap.contDiff.comp h

private theorem inversePoint_coord (c : V) (L : V ≃L[ℝ] V) (z : V) :
    c + L (inversePoint c L z) = z := by
  unfold inversePoint
  rw [L.apply_symm_apply, add_comm, sub_add_cancel]

/- The input of each restoration is finite dimensional. Work with the
underlying linear map so that the normed codomain of ContDiff fixes the
topology before constructing the continuous map. -/
private theorem smooth_linear_return
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Twelve →ₗ[ℝ] F) {u : V → Twelve} {W : Set V}
    (h : ContDiffOn ℝ ∞ u W) :
    ContDiffOn ℝ ∞ (fun z => A (u z)) W := by
  have hA : ContDiff ℝ ∞ (fun y : Twelve => A y) :=
    A.toContinuousLinearMap.contDiff
  exact hA.fun_comp_contDiffOn h

/- The smooth representative is only given on the ball in the new coordinates.
Its inverse image in the original coordinates need not be round. -/
private theorem restore_on_window
    (θ : V → CoverOneTensor) (Off : Set V)
    (c : V) (L : V ≃L[ℝ] V) (t : ℝ) (ht : 0 < t)
    (f : V → Twelve) (hf : ContDiffOn ℝ ∞ f (Metric.ball (0 : V) t))
    (hread : Set.EqOn f
      (fun x : V => tensorBodyRead ((θ (c + L x)).compContinuousLinearMap
        (fun _ : Fin 1 => L.toContinuousLinearMap)))
      (Metric.ball (0 : V) t ∩ (fun x : V => c + L x) ⁻¹' Off)) :
    ∃ (W : Set V) (g : V → CoverOneTensor),
      IsOpen W ∧ c ∈ W ∧ ContDiffOn ℝ ∞ g W ∧ Set.EqOn g θ (W ∩ Off) := by
  let O := Metric.ball (0 : V) t
  let x := inversePoint c L
  let W := x ⁻¹' O
  let g := fun z : V => restoreSlots L (f (x z))
  have hx : ContDiff ℝ ∞ x := inversePoint_smooth c L
  have hx0 : x c = 0 := by
    change L.symm (c - c) = 0
    rw [sub_self, map_zero]
  have hc : c ∈ W := by
    change x c ∈ Metric.ball (0 : V) t
    rw [hx0]
    exact Metric.mem_ball_self ht
  have hW : IsOpen W := Metric.isOpen_ball.preimage hx.continuous
  have hxO : Set.MapsTo x W O := fun _ hz => hz
  have hfx : ContDiffOn ℝ ∞ (f ∘ x) W :=
    hf.comp hx.contDiffOn hxO
  have hg : ContDiffOn ℝ ∞ g W :=
    smooth_linear_return (F := CoverOneTensor) (restoreSlots L).toLinearMap hfx
  refine ⟨W, g, hW, hc, hg, ?_⟩
  intro z hz
  have hz' : c + L (x z) = z := inversePoint_coord c L z
  have hOff : c + L (x z) ∈ Off := hz'.symm ▸ hz.2
  have hvalue : f (x z) =
      tensorBodyRead ((θ (c + L (x z))).compContinuousLinearMap
        (fun _ : Fin 1 => L.toContinuousLinearMap)) :=
    hread (x := x z) ⟨hz.1, hOff⟩
  change restoreSlots L (f (x z)) = θ z
  rw [hvalue, restoreSlots_read, hz']

/- On the regular locus there is no change of coordinates to undo.
In particular this step imposes no condition on the raw read at an axis point. -/
private theorem regular_window
    (θ : V → CoverOneTensor) (Off : Set V) (hOff : IsOpen Off)
    (h : ContDiffOn ℝ ∞ (fun z => tensorBodyRead (θ z)) Off)
    (c : V) (hc : c ∈ Off) :
    ∃ (W : Set V) (g : V → CoverOneTensor),
      IsOpen W ∧ c ∈ W ∧ ContDiffOn ℝ ∞ g W ∧ Set.EqOn g θ (W ∩ Off) := by
  have hreturn : ContDiffOn ℝ ∞
      (fun z => tensorBodyReturn (tensorBodyRead (θ z))) Off :=
    smooth_linear_return (F := CoverOneTensor) tensorBodyReturn.toLinearMap h
  have hθ : ContDiffOn ℝ ∞ θ Off := by
    apply hreturn.congr
    intro z _
    exact (tensorBodyReturn_read (θ z)).symm
  exact ⟨Off, θ, hOff, hc, hθ, fun _ _ => rfl⟩

/- Restrict density to the open overlap before using continuity. Both
representatives are arbitrary away from their own windows. -/
private theorem agree_on_overlap
    (U Off : Set V) (hdense : U ⊆ closure Off)
    (θ : V → CoverOneTensor)
    (W₁ W₂ : Set V) (g₁ g₂ : V → CoverOneTensor)
    (h₁ : IsOpen W₁) (h₂ : IsOpen W₂) (hsub : W₁ ⊆ U)
    (hg₁ : ContDiffOn ℝ ∞ g₁ W₁) (hg₂ : ContDiffOn ℝ ∞ g₂ W₂)
    (he₁ : Set.EqOn g₁ θ (W₁ ∩ Off)) (he₂ : Set.EqOn g₂ θ (W₂ ∩ Off)) :
    Set.EqOn g₁ g₂ (W₁ ∩ W₂) := by
  let D := W₁ ∩ W₂
  have hopen : IsOpen D := h₁.inter h₂
  have hclosure : D ⊆ closure (D ∩ Off) := by
    intro z hz
    have hzU : z ∈ U := hsub hz.1
    exact hopen.inter_closure ⟨hz, hdense hzU⟩
  have hreg : Set.EqOn g₁ g₂ (D ∩ Off) := by
    intro z hz
    have hv₁ : g₁ z = θ z := he₁ ⟨hz.1.1, hz.2⟩
    have hv₂ : g₂ z = θ z := he₂ ⟨hz.1.2, hz.2⟩
    exact hv₁.trans hv₂.symm
  have hc₁ : ContinuousOn g₁ D := hg₁.continuousOn.mono Set.inter_subset_left
  have hc₂ : ContinuousOn g₂ D := hg₂.continuousOn.mono Set.inter_subset_right
  exact hreg.of_subset_closure hc₁ hc₂ Set.inter_subset_left hclosure

/- For each point of U choose a patch, cutting it down to U. This allows
the density hypothesis to be used even when an affine ball extends outside
the uniformizing source. -/
private theorem restrict_windows
    (U Off : Set V) (hU : IsOpen U) (θ : V → CoverOneTensor)
    (hw : ∀ c ∈ U, ∃ (W : Set V) (g : V → CoverOneTensor),
      IsOpen W ∧ c ∈ W ∧ ContDiffOn ℝ ∞ g W ∧ Set.EqOn g θ (W ∩ Off)) :
    ∀ c : U, ∃ (W : Set V) (g : V → CoverOneTensor),
      IsOpen W ∧ c.val ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ ∞ g W ∧
        Set.EqOn g θ (W ∩ Off) := by
  intro c
  obtain ⟨B, g, hB, hc, hg, he⟩ := hw c.val c.property
  refine ⟨B ∩ U, g, hB.inter hU, ⟨hc, c.property⟩, Set.inter_subset_right,
    hg.mono Set.inter_subset_left, ?_⟩
  intro z hz
  exact he ⟨hz.1.1, hz.2⟩

/- A diagonal choice of values on U is smooth since it agrees on each
whole patch with the representative chosen at its center. -/
private theorem glue_windows
    (U Off : Set V) (hU : IsOpen U) (hOff : Off ⊆ U) (hdense : U ⊆ closure Off)
    (θ : V → CoverOneTensor)
    (hw : ∀ c ∈ U, ∃ (W : Set V) (g : V → CoverOneTensor),
      IsOpen W ∧ c ∈ W ∧ ContDiffOn ℝ ∞ g W ∧ Set.EqOn g θ (W ∩ Off)) :
    ∃ F : V → CoverOneTensor, ContDiffOn ℝ ∞ F U ∧ Set.EqOn F θ Off := by
  classical
  choose W g h using restrict_windows U Off hU θ hw
  have hopen (c : U) : IsOpen (W c) := (h c).1
  have hmem (c : U) : c.val ∈ W c := (h c).2.1
  have hsub (c : U) : W c ⊆ U := (h c).2.2.1
  have hdiff (c : U) : ContDiffOn ℝ ∞ (g c) (W c) := (h c).2.2.2.1
  have hread (c : U) : Set.EqOn (g c) θ (W c ∩ Off) := (h c).2.2.2.2
  have hcompat (a b : U) : Set.EqOn (g a) (g b) (W a ∩ W b) :=
    agree_on_overlap U Off hdense θ (W a) (W b) (g a) (g b)
      (hopen a) (hopen b) (hsub a) (hdiff a) (hdiff b) (hread a) (hread b)
  let F := fun z : V => if hz : z ∈ U then g ⟨z, hz⟩ z else θ z
  have hchosen (z : V) (hz : z ∈ U) : F z = g ⟨z, hz⟩ z := by
    dsimp only [F]
    rw [dite_eq_left hz]
  have heq (c : U) : Set.EqOn F (g c) (W c) := by
    intro z hz
    have hzU := hsub c hz
    let b : U := ⟨z, hzU⟩
    have hb : z ∈ W b := hmem b
    calc
      F z = g b z := hchosen z hzU
      _ = g c z := hcompat b c ⟨hb, hz⟩
  have hlocal (c : U) : ContDiffOn ℝ ∞ F (W c) := by
    apply (hdiff c).congr
    intro z hz
    exact heq c hz
  have hglobal : ContDiffOn ℝ ∞ F U := by
    apply contDiffOn_of_locally_contDiffOn
    intro z hz
    let c : U := ⟨z, hz⟩
    refine ⟨W c, hopen c, hmem c, ?_⟩
    exact (hlocal c).mono Set.inter_subset_right
  refine ⟨F, hglobal, ?_⟩
  intro z hz
  let c : U := ⟨z, hOff hz⟩
  have hwz : z ∈ W c := hmem c
  exact (heq c hwz).trans (hread c ⟨hwz, hz⟩)

/- The two kinds of patches are obtained from the same raw field. The
normal projection identifies which points require the axis hypothesis. -/
private theorem native_windows
    (U Off : Set V) (hopen : IsOpen Off)
    (hregular : ∀ c ∈ U, ASDGeometry.normalProjection c ≠ 0 → c ∈ Off)
    (θ : V → CoverOneTensor)
    (hsmooth : ContDiffOn ℝ ∞ (fun z => tensorBodyRead (θ z)) Off)
    (haxis : ∀ c ∈ U, ASDGeometry.normalProjection c = 0 →
        ∃ (L : V ≃L[ℝ] V) (t : ℝ), 0 < t ∧
          let coord := fun x : V => c + L x
          let O := Metric.ball (0 : V) t
          let u := fun x : V => tensorBodyRead
            ((θ (coord x)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
          ∃ f : V → Twelve, ContDiffOn ℝ ∞ f O ∧ Set.EqOn f u (O ∩ coord ⁻¹' Off)) :
    ∀ c ∈ U, ∃ (W : Set V) (g : V → CoverOneTensor),
      IsOpen W ∧ c ∈ W ∧ ContDiffOn ℝ ∞ g W ∧ Set.EqOn g θ (W ∩ Off) := by
  intro c hc
  by_cases hn : ASDGeometry.normalProjection c = 0
  · obtain ⟨L, t, ht, hrep⟩ := haxis c hc hn
    obtain ⟨f, hf, he⟩ := hrep
    exact restore_on_window θ Off c L t ht f hf he
  · have hcOff : c ∈ Off := hregular c hc hn
    exact regular_window θ Off hopen hsmooth c hcOff

/-- Smooth germs for the affine twelve coordinates suffice in the original
chart. The extension is compared with the raw field only off the axis,
and the deck law follows from its values there. -/
theorem every_smooth_axis_germ_restores_the_same_native_tensor_and_its_deck_action :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientCharts
      letI := G.ambientManifold
      ∀ (s : Completion.Surface disk) (T : ASDAdjoint.CovariantTensor S.bundle 1),
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let θ := actualOriginalNativeTensorRawCoverRead S.bundle C 1 T
      ContDiffOn ℝ ∞ (fun z => tensorBodyRead (θ z)) Off →
      (∀ c ∈ U, ASDGeometry.normalProjection c = 0 →
        ∃ (L : V ≃L[ℝ] V) (t : ℝ), 0 < t ∧
          let coord := fun x : V => c + L x
          let O := Metric.ball (0 : V) t
          let u := fun x : V => tensorBodyRead
            ((θ (coord x)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
          ∃ f : V → Twelve, ContDiffOn ℝ ∞ f O ∧ Set.EqOn f u (O ∩ coord ⁻¹' Off)) →
      ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle C 1 T := by
  intro Knot disk ν omega S G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro s T C U Off θ hsmooth haxis
  have hU : IsOpen U := C.uniformizing_open
  have hopen : IsOpen Off := C.offAxis_open
  have hOff : Off ⊆ U := by
    intro z hz
    exact hz.1
  have hdense : U ⊆ closure Off :=
    actual_off_axis_source_dense_in_uniformizing_source (ν := ν) C.chart
  have hregular : ∀ c ∈ U, ASDGeometry.normalProjection c ≠ 0 → c ∈ Off := by
    intro c hc hn
    exact (actual_off_axis_source_iff (ν := ν) C.chart c).mpr ⟨hc, hn⟩
  have hw := native_windows U Off hopen hregular θ hsmooth haxis
  obtain ⟨F, hF, hread⟩ := glue_windows U Off hU hOff hdense θ hw
  refine smooth_native_cover_read_is_actual_deck_equivariant S.bundle C 1 T F hF ?_
  intro z v
  have hpoint : F z.val = θ z.val := hread z.property
  rw [hpoint]
  exact actual_original_native_tensor_raw_cover_read_apply S.bundle C 1 T z v

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientCharts
      letI := G.ambientManifold
      ∀ (s : Completion.Surface disk) (T : ASDAdjoint.CovariantTensor S.bundle 1),
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let θ := actualOriginalNativeTensorRawCoverRead S.bundle C 1 T
      ContDiffOn ℝ ∞ (fun z => tensorBodyRead (θ z)) Off →
      (∀ c ∈ U, ASDGeometry.normalProjection c = 0 →
        ∃ (L : V ≃L[ℝ] V) (t : ℝ), 0 < t ∧
          let coord := fun x : V => c + L x
          let O := Metric.ball (0 : V) t
          let u := fun x : V => tensorBodyRead
            ((θ (coord x)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
          ∃ f : V → Twelve, ContDiffOn ℝ ∞ f O ∧ Set.EqOn f u (O ∩ coord ⁻¹' Off)) →
      ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle C 1 T := every_smooth_axis_germ_restores_the_same_native_tensor_and_its_deck_action.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEverySmoothAxisGermRestoresTheSameNativeTensorAndItsDeckAction
