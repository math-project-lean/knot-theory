import GaugeShift
import TraceRowsDecay036
import ScaledFirst036
import KnotHolonomy.ProofExecution20261113.OriginalDenseNativeCoefficientsDetermineAnInvariantForm

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology Function
open scoped Topology ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open OX07 SC24 SC22R1 Knot036.Forms

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalPhysicalPullbacksGlueAcrossTheZeroRegion

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M} {k : ℕ}

/- The pullback of the physical reading lives on an open subset
   of the model even when the physical coordinate is specified only
   after composition with the quotient projection. -/
private theorem physical_germ
    (i : N.Chart) (z : N.Model) (hz : z ∈ N.domain i)
    (W : Set M) (hW : IsOpen W) (hq : N.projection i z ∈ W)
    (φ : M → N.Model) (w a : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ)
    (hr : ∀ y ∈ N.domain i, N.projection i y ∈ W →
      let ψ := φ ∘ N.projection i
      ContDiffAt ℝ ∞ ψ y ∧ ContDiffAt ℝ ∞ w (ψ y) ∧
        a y = (w (ψ y)).compContinuousLinearMap (fderiv ℝ ψ y)) :
    let ψ := φ ∘ N.projection i
    ContDiffAt ℝ ∞ a z ∧
    extDeriv a z = (extDeriv w (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) := by
  intro ψ
  let D := N.domain i ∩ N.projection i ⁻¹' W
  have hD : IsOpen D :=
    (N.projection_continuous i).isOpen_inter_preimage (N.domain_open i) hW
  have hzD : z ∈ D := ⟨hz, hq⟩
  have hs : ContDiffOn ℝ ∞ ψ D := by
    intro y hy
    exact (hr y hy.1 hy.2).1.contDiffWithinAt
  have hw : ContDiffOn ℝ ∞ (w ∘ ψ) D := by
    intro y hy
    obtain ⟨hψ, hwy, _⟩ := hr y hy.1 hy.2
    exact (hwy.comp y hψ).contDiffWithinAt
  let b := fun y => (w (ψ y)).compContinuousLinearMap (fderiv ℝ ψ y)
  have hb : ContDiffOn ℝ ∞ b D :=
    SC01.contDiffOn_alternatingPullback hw (hs.fderiv_of_isOpen hD (by simp))
  have he : a =ᶠ[𝓝 z] b := by
    filter_upwards [hD.eventually_mem hzD] with y hy
    exact (hr y hy.1 hy.2).2.2
  refine ⟨(hb.contDiffAt (hD.mem_nhds hzD)).congr_of_eventuallyEq he, ?_⟩
  obtain ⟨hψ, hwz, _⟩ := hr z hz hq
  exact he.extDeriv_eq.trans
    (extDeriv_pullback (hwz.differentiableAt (by simp)) hψ (by simp))

/- The same φ and w must work on every chart above W. Hence
   the two maps being differentiated coincide on the open source. -/
private theorem physical_change
    (i j : N.Chart) (D : Set N.Model) (hD : IsOpen D)
    (f : N.Model → N.Model) (hf : ContDiffOn ℝ ∞ f D)
    (hp : ∀ y ∈ D, N.projection j (f y) = N.projection i y)
    (z : N.Model) (hz : z ∈ D)
    (L : N.Model ≃L[ℝ] N.Model)
    (hL : L.toContinuousLinearMap = fderivWithin ℝ f D z)
    (φ : M → N.Model) (w : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ)
    (hs : ContDiffAt ℝ ∞ (φ ∘ N.projection j) (f z)) :
    let ψ := φ ∘ N.projection i
    let χ := φ ∘ N.projection j
    ((w (χ (f z))).compContinuousLinearMap (fderiv ℝ χ (f z))).compContinuousLinearMap
        L.toContinuousLinearMap =
      (w (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) := by
  intro ψ χ
  have he : χ ∘ f =ᶠ[𝓝 z] ψ := by
    filter_upwards [hD.eventually_mem hz] with y hy
    exact congrArg φ (hp y hy)
  have hd : fderiv ℝ ψ z = (fderiv ℝ χ (f z)).comp L.toContinuousLinearMap := by
    rw [← he.fderiv_eq, hL, fderivWithin_of_isOpen hD hz]
    exact fderiv_comp z (hs.differentiableAt (by simp))
      ((hf.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp))
  have hv : χ (f z) = ψ z := he.eq_of_nhds
  rw [hd, hv]
  rfl

/- The two prescriptions agree on the overlap. Only points outside
   both open sets require extra input to extend through the boundary. -/
private theorem lift_from_two_regions
    (V U : Set M) (hV : IsOpen V) (hU : IsOpen U)
    (i : N.Chart)
    (a : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ)
    (hs : ∀ z ∈ N.domain i, N.projection i z ∈ V → ContDiffAt ℝ ∞ a z)
    (hzero : ∀ z ∈ N.domain i, N.projection i z ∈ V → N.projection i z ∈ U → a z = 0)
    (hb : ∀ z ∈ N.domain i, N.projection i z ∉ V ∪ U →
      ∃ b : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ, ContDiffAt ℝ ∞ b z ∧
        ∀ᶠ y in 𝓝 z, (N.projection i y ∈ V → b y = a y) ∧
          (N.projection i y ∈ U → b y = 0)) :
    ∀ z ∈ N.domain i, ∃ b : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ,
      ContDiffAt ℝ ∞ b z ∧
      ∀ᶠ y in 𝓝 z, N.projection i y ∈ V ∪ U →
        b y = (N.projection i ⁻¹' V).indicator a y := by
  intro z hz
  have hp : ContinuousAt (N.projection i) z :=
    (N.projection_continuous i).continuousAt ((N.domain_open i).mem_nhds hz)
  by_cases hv : N.projection i z ∈ V
  · refine ⟨a, hs z hz hv, ?_⟩
    filter_upwards [hp.eventually (hV.eventually_mem hv)] with y hy
    exact fun _ => (Set.indicator_of_mem (show y ∈ N.projection i ⁻¹' V from hy) a).symm
  by_cases hu : N.projection i z ∈ U
  · refine ⟨fun _ => 0, contDiffAt_const, ?_⟩
    filter_upwards [(N.domain_open i).eventually_mem hz,
      hp.eventually (hU.eventually_mem hu)] with y hy hyu
    intro _
    by_cases hyV : y ∈ N.projection i ⁻¹' V
    · rw [Set.indicator_of_mem hyV, hzero y hy hyV hyu]
    · rw [Set.indicator_of_notMem hyV]
  obtain ⟨b, hsb, he⟩ := hb z hz (fun h => h.elim hv hu)
  refine ⟨b, hsb, ?_⟩
  filter_upwards [he] with y hy
  intro h
  by_cases hyV : y ∈ N.projection i ⁻¹' V
  · rw [Set.indicator_of_mem hyV]
    exact hy.1 hyV
  · rw [Set.indicator_of_notMem hyV]
    exact hy.2 (h.resolve_left hyV)

/- All changes of chart over the retained region are controlled
   by the physical reading at one base point. The other branch has
   zero on both sides, independently of the derivative. -/
private theorem invariant_for_indicator
    (V : Set M)
    (a : N.Chart → N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ)
    (hphys : ∀ q ∈ V, ∃ (W : Set M) (φ : M → N.Model)
        (w : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ), q ∈ W ∧
        ∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ W →
          let ψ := φ ∘ N.projection i
          ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ w (ψ z) ∧
            a i z = (w (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z))
    (i j : N.Chart) (D : Set N.Model) (hD : IsOpen D) (hi : D ⊆ N.domain i)
    (f : N.Model → N.Model) (hf : ContDiffOn ℝ ∞ f D)
    (hj : MapsTo f D (N.domain j))
    (hp : ∀ y ∈ D, N.projection j (f y) = N.projection i y)
    (L : N.Model → N.Model ≃L[ℝ] N.Model)
    (hL : ∀ z ∈ D, (L z).toContinuousLinearMap = fderivWithin ℝ f D z) :
    ∀ z ∈ D,
      ((N.projection j ⁻¹' V).indicator (a j) (f z)).compContinuousLinearMap
        (L z).toContinuousLinearMap = (N.projection i ⁻¹' V).indicator (a i) z := by
  intro z hz
  have hiff : f z ∈ N.projection j ⁻¹' V ↔ z ∈ N.projection i ⁻¹' V := by
    simp only [mem_preimage, hp z hz]
  by_cases hv : z ∈ N.projection i ⁻¹' V
  · obtain ⟨W, φ, w, hw, hr⟩ := hphys (N.projection i z) hv
    have hw' : N.projection j (f z) ∈ W := (hp z hz).symm ▸ hw
    have hsrc := hr i z (hi hz) hw
    have htgt := hr j (f z) (hj hz) hw'
    rw [Set.indicator_of_mem (hiff.mpr hv), Set.indicator_of_mem hv,
      htgt.2.2, hsrc.2.2]
    exact physical_change (N := N) i j D hD f hf hp z hz (L z) (hL z hz) φ w htgt.1
  · rw [Set.indicator_of_notMem (mt hiff.mp hv), Set.indicator_of_notMem hv]
    rfl

/-- Glue a local physical form on V to zero on U. On the remainder
only the two trace conditions for a local lift are required. The
exterior derivative is read in every admissible physical coordinate,
including coordinates other than the ones used to prove existence. -/
theorem local_physical_pullbacks_glue_across_the_zero_region :
  ∀ {M : Type} [TopologicalSpace M] (N : NativeAtlasData M) {k : ℕ}
    (V U : Set M), IsOpen V → IsOpen U → Dense (V ∪ U) →
    ∀ a : N.Chart → N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ,
    let Reads := fun (W : Set M) (φ : M → N.Model)
        (w : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ) =>
      ∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ W →
        let ψ := φ ∘ N.projection i
        ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ w (ψ z) ∧
          a i z = (w (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z)
    (∀ q ∈ V, ∃ (W : Set M) (φ : M → N.Model)
      (w : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ),
      IsOpen W ∧ q ∈ W ∧ W ⊆ V ∧ Reads W φ w) →
    (∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ V →
      N.projection i z ∈ U → a i z = 0) →
    (∀ i, ∀ z ∈ N.domain i, N.projection i z ∉ V ∪ U →
      ∃ b : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ, ContDiffAt ℝ ∞ b z ∧
        ∀ᶠ y in 𝓝 z, (N.projection i y ∈ V → b y = a i y) ∧
          (N.projection i y ∈ U → b y = 0)) →
    ∃ α : InvariantForm N k,
      (∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ V →
        α.coefficient i z = a i z ∧ α.coefficient i =ᶠ[𝓝 z] a i ∧
        (derivForm α).coefficient i z = extDeriv (a i) z) ∧
      (∀ (W : Set M) (φ : M → N.Model)
        (w : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ),
        IsOpen W → W ⊆ V → Reads W φ w →
        ∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ W →
          let ψ := φ ∘ N.projection i
          α.coefficient i z = (w (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) ∧
          (derivForm α).coefficient i z =
            (extDeriv w (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z)) ∧
      (∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ U →
        α.coefficient i z = 0 ∧ (derivForm α).coefficient i z = 0) ∧
      (∀ i, ∀ z ∈ N.domain i, ∀ b : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ,
        ContDiffAt ℝ ∞ b z →
        (∀ᶠ y in 𝓝 z, (N.projection i y ∈ V → b y = a i y) ∧
          (N.projection i y ∈ U → b y = 0)) →
        α.coefficient i =ᶠ[𝓝 z] b ∧
        (derivForm α).coefficient i z = extDeriv b z) ∧
      ∀ β : InvariantForm N k,
        (∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ V → β.coefficient i z = a i z) →
        (∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ U → β.coefficient i z = 0) →
        ∀ i, EqOn (β.coefficient i) (α.coefficient i) (N.domain i) ∧
          EqOn ((derivForm β).coefficient i) ((derivForm α).coefficient i) (N.domain i) := by
  intro M _ N k V U hV hU hdense a Reads hphys hzero hboundary
  let c := fun i => (N.projection i ⁻¹' V).indicator (a i)
  have hs : ∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ V →
      ContDiffAt ℝ ∞ (a i) z := by
    intro i z hz hv
    obtain ⟨W, φ, w, hW, hq, _, hr⟩ := hphys _ hv
    exact (physical_germ (N := N) i z hz W hW hq φ w (a i) (hr i)).1
  have hlift : ∀ i, ∀ z ∈ N.domain i,
      ∃ b : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ, ContDiffAt ℝ ∞ b z ∧
        ∀ᶠ y in 𝓝 z, N.projection i y ∈ V ∪ U → b y = c i y := by
    intro i
    exact lift_from_two_regions (N := N) V U hV hU i (a i) (hs i)
      (hzero i) (hboundary i)
  have hread : ∀ q ∈ V, ∃ (W : Set M) (φ : M → N.Model)
      (w : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ), q ∈ W ∧ Reads W φ w := by
    intro q hq
    obtain ⟨W, φ, w, _, hmem, _, hr⟩ := hphys q hq
    exact ⟨W, φ, w, hmem, hr⟩
  have inv := invariant_for_indicator (N := N) V a hread
  -- The indicator is invariant on all chart domains, since membership
  -- in V is a condition on the common projection. We only need its
  -- restriction to the dense union to apply the gluing theorem.
  have hdeck : ∀ i, ∀ g : ZMod (N.order i), ∀ z ∈ N.domain i,
      N.projection i z ∈ V ∪ U →
      (c i (N.deck i g z)).compContinuousLinearMap
        (N.deckDerivative i g z).toContinuousLinearMap = c i z := by
    intro i g z hz _
    exact inv i i (N.domain i) (N.domain_open i) (Subset.refl _)
      (N.deck i g) (N.deck_smooth i g)
      (fun _ hy => N.deck_mem i g _ hy) (N.deck_projection i g)
      (N.deckDerivative i g) (N.deckDerivative_eq i g) z hz
  have harrow : ∀ p, ∀ z ∈ N.arrowDomain p,
      N.projection (N.sourceChart p) z ∈ V ∪ U →
      (c (N.targetChart p) (N.arrow p z)).compContinuousLinearMap
        (N.derivative p z).toContinuousLinearMap = c (N.sourceChart p) z := by
    intro p z hz _
    exact inv (N.sourceChart p) (N.targetChart p)
      (N.arrowDomain p) (N.arrowDomain_open p) (N.arrowDomain_subset p)
      (N.arrow p) (N.arrow_smooth p)
      (fun _ hy => N.arrow_mem p _ hy) (N.arrow_projection p)
      (N.derivative p) (N.derivative_eq p) z hz
  obtain ⟨α, ha, hgerm, hvan, huniq⟩ :=
    OriginalDenseNativeCoefficientsDetermineAnInvariantForm.dense_native_coefficients_determine_an_invariant_form
      N (V ∪ U) hdense c hlift hdeck harrow
  have hvRead : ∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ V →
      α.coefficient i z = a i z ∧ α.coefficient i =ᶠ[𝓝 z] a i ∧
      (derivForm α).coefficient i z = extDeriv (a i) z := by
    intro i z hz hv
    refine ⟨(ha i z hz (Or.inl hv)).trans
      (Set.indicator_of_mem (show z ∈ N.projection i ⁻¹' V from hv) (a i)), ?_⟩
    apply hgerm i z hz (a i) (hs i z hz hv)
    have hp := (N.projection_continuous i).continuousAt ((N.domain_open i).mem_nhds hz)
    filter_upwards [hp.eventually (hV.eventually_mem hv)] with y hy
    exact fun _ => (Set.indicator_of_mem (show y ∈ N.projection i ⁻¹' V from hy) (a i)).symm
  refine ⟨α, hvRead, ?_, ?_, ?_, ?_⟩
  · intro W φ w hW hw hr i z hz hq ψ
    obtain ⟨hval, _, hd⟩ := hvRead i z hz (hw hq)
    have hcalc := physical_germ (N := N) i z hz W hW hq φ w (a i) (hr i)
    constructor
    · exact hval.trans (hr i z hz hq).2.2
    · exact hd.trans hcalc.2
  · intro i z hz hu
    apply hvan i z hz
    have hp := (N.projection_continuous i).continuousAt ((N.domain_open i).mem_nhds hz)
    filter_upwards [(N.domain_open i).eventually_mem hz,
      hp.eventually (hU.eventually_mem hu)] with y hy hyu
    intro _
    unfold c
    by_cases hv : y ∈ N.projection i ⁻¹' V
    · rw [Set.indicator_of_mem hv, hzero i y hy hv hyu]
    · rw [Set.indicator_of_notMem hv]
  · intro i z hz b hb he
    apply hgerm i z hz b hb
    filter_upwards [he] with y hy
    intro h
    unfold c
    by_cases hv : y ∈ N.projection i ⁻¹' V
    · rw [Set.indicator_of_mem hv]
      exact hy.1 hv
    · rw [Set.indicator_of_notMem hv]
      exact hy.2 (h.resolve_left hv)
  · intro β hbV hbU
    apply huniq β
    intro i z hz h
    unfold c
    by_cases hv : z ∈ N.projection i ⁻¹' V
    · rw [Set.indicator_of_mem hv]
      exact hbV i z hz hv
    · rw [Set.indicator_of_notMem hv]
      exact hbU i z hz (h.resolve_left hv)

private theorem checkedExpected :
  ∀ {M : Type} [TopologicalSpace M] (N : NativeAtlasData M) {k : ℕ}
    (V U : Set M), IsOpen V → IsOpen U → Dense (V ∪ U) →
    ∀ a : N.Chart → N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ,
    let Reads := fun (W : Set M) (φ : M → N.Model)
        (w : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ) =>
      ∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ W →
        let ψ := φ ∘ N.projection i
        ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ w (ψ z) ∧
          a i z = (w (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z)
    (∀ q ∈ V, ∃ (W : Set M) (φ : M → N.Model)
      (w : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ),
      IsOpen W ∧ q ∈ W ∧ W ⊆ V ∧ Reads W φ w) →
    (∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ V →
      N.projection i z ∈ U → a i z = 0) →
    (∀ i, ∀ z ∈ N.domain i, N.projection i z ∉ V ∪ U →
      ∃ b : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ, ContDiffAt ℝ ∞ b z ∧
        ∀ᶠ y in 𝓝 z, (N.projection i y ∈ V → b y = a i y) ∧
          (N.projection i y ∈ U → b y = 0)) →
    ∃ α : InvariantForm N k,
      (∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ V →
        α.coefficient i z = a i z ∧ α.coefficient i =ᶠ[𝓝 z] a i ∧
        (derivForm α).coefficient i z = extDeriv (a i) z) ∧
      (∀ (W : Set M) (φ : M → N.Model)
        (w : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ),
        IsOpen W → W ⊆ V → Reads W φ w →
        ∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ W →
          let ψ := φ ∘ N.projection i
          α.coefficient i z = (w (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) ∧
          (derivForm α).coefficient i z =
            (extDeriv w (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z)) ∧
      (∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ U →
        α.coefficient i z = 0 ∧ (derivForm α).coefficient i z = 0) ∧
      (∀ i, ∀ z ∈ N.domain i, ∀ b : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ,
        ContDiffAt ℝ ∞ b z →
        (∀ᶠ y in 𝓝 z, (N.projection i y ∈ V → b y = a i y) ∧
          (N.projection i y ∈ U → b y = 0)) →
        α.coefficient i =ᶠ[𝓝 z] b ∧
        (derivForm α).coefficient i z = extDeriv b z) ∧
      ∀ β : InvariantForm N k,
        (∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ V → β.coefficient i z = a i z) →
        (∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ U → β.coefficient i z = 0) →
        ∀ i, EqOn (β.coefficient i) (α.coefficient i) (N.domain i) ∧
          EqOn ((derivForm β).coefficient i) ((derivForm α).coefficient i) (N.domain i) := local_physical_pullbacks_glue_across_the_zero_region

end KnotHolonomy.ProofExecution20261113.OriginalLocalPhysicalPullbacksGlueAcrossTheZeroRegion
