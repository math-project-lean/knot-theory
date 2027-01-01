import VerticalPart036
import TrivialKernel036
import FlatSourceRealize036
import IncomingPoint
import AddedFlat
import TestDensity036
import WeakClosure036
import FlatTwoForm036
import SignAt036
import PhysicalSeven
import FullGreen036
import ScalarCohomology036
import OutgoingCapGap
import RelativePoint
import OppositeExact036
import WeightedReading036
import ClosedIntersection036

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

namespace KnotHolonomy.ProofExecution20261113.OriginalDenseNativeCoefficientsDetermineAnInvariantForm

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M} {k : ℕ}

/- The image of a small open neighbourhood in the chart is open in the
   base. This argument also works at points with nontrivial stabilizer.
   In particular it does not use a local inverse of the projection. -/
private theorem agree_by_projection
    {S : Set M} (hS : Dense S)
    (i : N.Chart) (z : N.Model) (hz : z ∈ N.domain i)
    {f g : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (he : ∀ᶠ y in 𝓝 z, N.projection i y ∈ S → f y = g y) :
    f z = g z := by
  -- Density is required only along the chart source. For a smaller
  -- open arrow source its neighbourhood constraint enters through he.
  have hc : z ∈ closure (N.projection i ⁻¹' S) := by
    apply mem_closure_iff.mpr
    intro U hU hzU
    let W := U ∩ N.domain i
    have hw : IsOpen W := hU.inter (N.domain_open i)
    have hzW : z ∈ W := ⟨hzU, hz⟩
    have hp : IsOpen (N.projection i '' W) :=
      N.projection_open i W hw inter_subset_right
    obtain ⟨_, hq, y, hy, rfl⟩ :=
      hS.exists_mem_open hp ⟨_, z, hzW, rfl⟩
    exact ⟨y, hy.1, hq⟩
  -- This filter can be punctured at z. In particular the proof
  -- also gives the value at a point lying over the complement of S.
  have : NeBot (𝓝[N.projection i ⁻¹' S] z) :=
    mem_closure_iff_nhdsWithin_neBot.mp hc
  have he' : f =ᶠ[𝓝[N.projection i ⁻¹' S] z] g :=
    eventually_nhdsWithin_iff.mpr he
  exact tendsto_nhds_unique_of_eventuallyEq
    (hf.continuousWithinAt (s := N.projection i ⁻¹' S))
    (hg.continuousWithinAt (s := N.projection i ⁻¹' S)) he'

/- A pointwise smooth witness is enough. Continuity on a neighbourhood
   follows by first lowering the differentiability order to zero. -/
private theorem glue_in_chart
    {S : Set M} (hS : Dense S)
    (i : N.Chart) (a : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ)
    (hlift : ∀ z ∈ N.domain i,
      ∃ b : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ, ContDiffAt ℝ ∞ b z ∧
        ∀ᶠ y in 𝓝 z, N.projection i y ∈ S → b y = a y) :
    ∃ c : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ,
      ContDiffOn ℝ ∞ c (N.domain i) ∧
      (∀ z ∈ N.domain i, N.projection i z ∈ S → c z = a z) ∧
      ∀ z ∈ N.domain i, ∀ b : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ,
        ContDiffAt ℝ ∞ b z →
        (∀ᶠ y in 𝓝 z, N.projection i y ∈ S → b y = a y) →
        c =ᶠ[𝓝 z] b := by
  classical
  let w := fun (z : N.Model) (hz : z ∈ N.domain i) =>
    Classical.choose (hlift z hz)
  have hw : ∀ z, ∀ hz : z ∈ N.domain i,
      ContDiffAt ℝ ∞ (w z hz) z ∧
      ∀ᶠ y in 𝓝 z, N.projection i y ∈ S → w z hz y = a y :=
    fun z hz => Classical.choose_spec (hlift z hz)
  let c := fun z => if hz : z ∈ N.domain i then w z hz z else 0
  have hc : ∀ z, ∀ hz : z ∈ N.domain i, c z = w z hz z := by
    intro z hz
    exact dite_eq_left hz
  -- Comparing w z directly with the input a at z would not be valid
  -- over the complement of S. Compare w y with the same b at each
  -- nearby y, using equality on the dense set only.
  have germ : ∀ z ∈ N.domain i, ∀ b : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ,
      ContDiffAt ℝ ∞ b z →
      (∀ᶠ y in 𝓝 z, N.projection i y ∈ S → b y = a y) →
      c =ᶠ[𝓝 z] b := by
    intro z hz b hb he
    have hb₀ : ContDiffAt ℝ 0 b z := hb.of_le (by simp)
    have hbc : ∀ᶠ y in 𝓝 z, ContinuousAt b y :=
      (hb₀.eventually (by simp)).mono fun _ hy => hy.continuousAt
    have hnear : ∀ᶠ y in 𝓝 z, ∀ᶠ x in 𝓝 y,
        N.projection i x ∈ S → b x = a x :=
      eventually_eventually_nhds.mpr he
    filter_upwards [(N.domain_open i).eventually_mem hz, hbc, hnear]
      with y hy hby hey
    rw [hc y hy]
    apply agree_by_projection (N := N) hS i y hy (hw y hy).1.continuousAt hby
    filter_upwards [(hw y hy).2, hey] with x hx hbx
    intro hs
    calc
      w y hy x = a x := hx hs
      _ = b x := (hbx hs).symm
  refine ⟨c, ?_, ?_, germ⟩
  · intro z hz
    obtain ⟨b, hb, he⟩ := hlift z hz
    exact (hb.congr_of_eventuallyEq (germ z hz b hb he)).contDiffWithinAt
  · intro z hz hs
    rw [hc z hz]
    exact (hw z hz).2.self_of_nhds hs

/- A deck transformation and a change of charts have precisely the
   same continuation argument, with different open source sets. -/
private theorem continue_pullback
    {S : Set M} (hS : Dense S)
    (a c : N.Chart → N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ)
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) (N.domain i))
    (ha : ∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ S → c i z = a i z)
    (i j : N.Chart) (D : Set N.Model) (hD : IsOpen D) (hi : D ⊆ N.domain i)
    (f : N.Model → N.Model) (hf : ContDiffOn ℝ ∞ f D)
    (hj : MapsTo f D (N.domain j))
    (hp : ∀ z ∈ D, N.projection j (f z) = N.projection i z)
    (L : N.Model → N.Model ≃L[ℝ] N.Model)
    (hL : ∀ z ∈ D, (L z).toContinuousLinearMap = fderivWithin ℝ f D z)
    (ht : ∀ z ∈ D, N.projection i z ∈ S →
      (a j (f z)).compContinuousLinearMap (L z).toContinuousLinearMap = a i z) :
    ∀ z ∈ D, (c j (f z)).compContinuousLinearMap (L z).toContinuousLinearMap =
      c i z := by
  intro z hz
  let p := fun y => (c j (f y)).compContinuousLinearMap (fderiv ℝ f y)
  -- Use the actual derivative of f for regularity. The atlas
  -- identifies L with this derivative only on D.
  have hs : ContDiffOn ℝ ∞ p D :=
    SC01.contDiffOn_alternatingPullback ((hc j).comp hf hj)
      (hf.fderiv_of_isOpen hD (by simp))
  have hd : ∀ y ∈ D, (L y).toContinuousLinearMap = fderiv ℝ f y :=
    fun y hy => (hL y hy).trans (fderivWithin_of_isOpen hD hy)
  rw [hd z hz]
  change p z = c i z
  apply agree_by_projection (N := N) hS i z (hi hz)
    (hs.contDiffAt (hD.mem_nhds hz)).continuousAt
    ((hc i).contDiffAt ((N.domain_open i).mem_nhds (hi hz))).continuousAt
  filter_upwards [hD.eventually_mem hz] with y hy
  intro hsy
  have hty : N.projection j (f y) ∈ S := (hp y hy).symm ▸ hsy
  calc
    p y = (c j (f y)).compContinuousLinearMap (L y).toContinuousLinearMap := by
      rw [hd y hy]
    _ = (a j (f y)).compContinuousLinearMap (L y).toContinuousLinearMap := by
      rw [ha j _ (hj hy) hty]
    _ = a i y := ht y hy hsy
    _ = c i y := (ha i y (hi hy) hsy).symm

private theorem zero_on_germ
    (α : InvariantForm N k) (i : N.Chart) (z : N.Model) (hz : z ∈ N.domain i)
    (he : α.coefficient i =ᶠ[𝓝 z] (fun _ => 0)) :
    α.coefficient i z = 0 ∧ (derivForm α).coefficient i z = 0 := by
  refine ⟨he.eq_of_nhds, ?_⟩
  rw [← deriv_read α i z hz, d_open (N.domain_open i) hz, he.extDeriv_eq]
  change (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ N.Model ℂ)
    (fderiv ℝ (fun _ : N.Model => (0 : N.Model [⋀^Fin k]→L[ℝ] ℂ)) z) = 0
  rw [fderiv_const_apply, map_zero]

/-- Invariant forms are determined by their coefficients over a dense
set. The choice of extensions only affects off-domain representatives.
Both the value and derivative are read from any compatible germ. -/
theorem dense_native_coefficients_determine_an_invariant_form :
  ∀ {M : Type} [TopologicalSpace M] (N : NativeAtlasData M) {k : ℕ}
    (S : Set M), Dense S →
    ∀ a : N.Chart → N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ,
    (∀ i, ∀ z ∈ N.domain i,
      ∃ b : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ, ContDiffAt ℝ ∞ b z ∧
        ∀ᶠ y in 𝓝 z, N.projection i y ∈ S → b y = a i y) →
    (∀ i, ∀ g : ZMod (N.order i), ∀ z ∈ N.domain i,
      N.projection i z ∈ S →
      (a i (N.deck i g z)).compContinuousLinearMap
        (N.deckDerivative i g z).toContinuousLinearMap = a i z) →
    (∀ p, ∀ z ∈ N.arrowDomain p, N.projection (N.sourceChart p) z ∈ S →
      (a (N.targetChart p) (N.arrow p z)).compContinuousLinearMap
        (N.derivative p z).toContinuousLinearMap = a (N.sourceChart p) z) →
    ∃ α : InvariantForm N k,
      (∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ S →
        α.coefficient i z = a i z) ∧
      (∀ i, ∀ z ∈ N.domain i, ∀ b : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ,
        ContDiffAt ℝ ∞ b z →
        (∀ᶠ y in 𝓝 z, N.projection i y ∈ S → b y = a i y) →
        α.coefficient i =ᶠ[𝓝 z] b ∧
        (derivForm α).coefficient i z = extDeriv b z) ∧
      (∀ i, ∀ z ∈ N.domain i,
        (∀ᶠ y in 𝓝 z, N.projection i y ∈ S → a i y = 0) →
        α.coefficient i z = 0 ∧ (derivForm α).coefficient i z = 0) ∧
      ∀ β : InvariantForm N k,
        (∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ S →
          β.coefficient i z = a i z) →
        ∀ i, EqOn (β.coefficient i) (α.coefficient i) (N.domain i) ∧
          EqOn ((derivForm β).coefficient i) ((derivForm α).coefficient i) (N.domain i) := by
  intro M _ N k S hS a hlift hdeck harrow
  choose c hc using fun i => glue_in_chart (N := N) hS i (a i) (hlift i)
  have hs : ∀ i, ContDiffOn ℝ ∞ (c i) (N.domain i) :=
    fun i => (hc i).1
  have ha : ∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ S → c i z = a i z :=
    fun i => (hc i).2.1
  have hd : ∀ i, ∀ g : ZMod (N.order i), ∀ z ∈ N.domain i,
      (c i (N.deck i g z)).compContinuousLinearMap
        (N.deckDerivative i g z).toContinuousLinearMap = c i z := by
    intro i g
    exact continue_pullback (N := N) hS a c hs ha i i
      (N.domain i) (N.domain_open i) (Subset.refl _)
      (N.deck i g) (N.deck_smooth i g)
      (fun _ hy => N.deck_mem i g _ hy)
      (N.deck_projection i g)
      (N.deckDerivative i g) (N.deckDerivative_eq i g)
      (hdeck i g)
  have ht : ∀ p, ∀ z ∈ N.arrowDomain p,
      (c (N.targetChart p) (N.arrow p z)).compContinuousLinearMap
        (N.derivative p z).toContinuousLinearMap = c (N.sourceChart p) z := by
    intro p
    exact continue_pullback (N := N) hS a c hs ha (N.sourceChart p) (N.targetChart p)
      (N.arrowDomain p) (N.arrowDomain_open p) (N.arrowDomain_subset p)
      (N.arrow p) (N.arrow_smooth p)
      (fun _ hy => N.arrow_mem p _ hy)
      (N.arrow_projection p)
      (N.derivative p) (N.derivative_eq p)
      (harrow p)
  let α : InvariantForm N k := .mk c hs hd ht
  refine ⟨α, ha, ?_, ?_, ?_⟩
  · intro i z hz b hb he
    have hg := (hc i).2.2 z hz b hb he
    refine ⟨hg, ?_⟩
    calc
      (derivForm α).coefficient i z =
          extDerivWithin (α.coefficient i) (N.domain i) z :=
        (deriv_read α i z hz).symm
      _ = extDeriv (α.coefficient i) z :=
        d_open (N.domain_open i) hz _
      _ = extDeriv b z := hg.extDeriv_eq
  · intro i z hz he
    apply zero_on_germ α i z hz
    apply (hc i).2.2 z hz _ contDiffAt_const
    filter_upwards [he] with y hy
    exact fun hsy => (hy hsy).symm
  · intro β hβ i
    have agree : ∀ z ∈ N.domain i, c i =ᶠ[𝓝 z] β.coefficient i := by
      intro z hz
      apply (hc i).2.2 z hz _
        ((β.smooth i).contDiffAt ((N.domain_open i).mem_nhds hz))
      filter_upwards [(N.domain_open i).eventually_mem hz] with y hy
      exact hβ i y hy
    -- No comparison outside the domain is available, since β may
    -- have arbitrary off-domain representatives.
    constructor
    · intro z hz
      exact (agree z hz).symm.eq_of_nhds
    · intro z hz
      have he : β.coefficient i =ᶠ[𝓝 z] α.coefficient i :=
        (agree z hz).symm
      calc
        (derivForm β).coefficient i z =
            extDerivWithin (β.coefficient i) (N.domain i) z :=
          (deriv_read β i z hz).symm
        _ = extDerivWithin (α.coefficient i) (N.domain i) z :=
          he.extDerivWithin_eq_nhds
        _ = (derivForm α).coefficient i z :=
          deriv_read α i z hz

private theorem checkedExpected :
  ∀ {M : Type} [TopologicalSpace M] (N : NativeAtlasData M) {k : ℕ}
    (S : Set M), Dense S →
    ∀ a : N.Chart → N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ,
    (∀ i, ∀ z ∈ N.domain i,
      ∃ b : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ, ContDiffAt ℝ ∞ b z ∧
        ∀ᶠ y in 𝓝 z, N.projection i y ∈ S → b y = a i y) →
    (∀ i, ∀ g : ZMod (N.order i), ∀ z ∈ N.domain i,
      N.projection i z ∈ S →
      (a i (N.deck i g z)).compContinuousLinearMap
        (N.deckDerivative i g z).toContinuousLinearMap = a i z) →
    (∀ p, ∀ z ∈ N.arrowDomain p, N.projection (N.sourceChart p) z ∈ S →
      (a (N.targetChart p) (N.arrow p z)).compContinuousLinearMap
        (N.derivative p z).toContinuousLinearMap = a (N.sourceChart p) z) →
    ∃ α : InvariantForm N k,
      (∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ S →
        α.coefficient i z = a i z) ∧
      (∀ i, ∀ z ∈ N.domain i, ∀ b : N.Model → N.Model [⋀^Fin k]→L[ℝ] ℂ,
        ContDiffAt ℝ ∞ b z →
        (∀ᶠ y in 𝓝 z, N.projection i y ∈ S → b y = a i y) →
        α.coefficient i =ᶠ[𝓝 z] b ∧
        (derivForm α).coefficient i z = extDeriv b z) ∧
      (∀ i, ∀ z ∈ N.domain i,
        (∀ᶠ y in 𝓝 z, N.projection i y ∈ S → a i y = 0) →
        α.coefficient i z = 0 ∧ (derivForm α).coefficient i z = 0) ∧
      ∀ β : InvariantForm N k,
        (∀ i, ∀ z ∈ N.domain i, N.projection i z ∈ S →
          β.coefficient i z = a i z) →
        ∀ i, EqOn (β.coefficient i) (α.coefficient i) (N.domain i) ∧
          EqOn ((derivForm β).coefficient i) ((derivForm α).coefficient i) (N.domain i) := dense_native_coefficients_determine_an_invariant_form

end KnotHolonomy.ProofExecution20261113.OriginalDenseNativeCoefficientsDetermineAnInvariantForm
