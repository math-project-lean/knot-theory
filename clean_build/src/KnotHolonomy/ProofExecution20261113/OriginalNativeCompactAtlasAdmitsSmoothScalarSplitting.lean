import TopPatch036

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
open Knot036.Chart
open Knot036.Trivial
open Knot036.Clear
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness P043NativeChannelCores
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace GG29Construction
open P039OriginalChannelDensity P043ChannelMeasureTransport

open scoped InnerProductSpace
open P053N12OriginalChannelDifferential

open OX07
open SC24
open SC22R1
open SC25
open Knot036.Forms

open Knot036.Box

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactAtlasAdmitsSmoothScalarSplitting

private theorem small_cut {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (N : NativeAtlasData M) (B : NativeAtlasLaws N) (p : M) (U : Set M)
    (ho : IsOpen U) (hp : p ∈ U) :
    ∃ f : M → ℝ, SmoothScalar N f ∧ tsupport f ⊆ U ∧ ∀ᶠ x in 𝓝 p, f x = 1 := by
  obtain ⟨W, hW, hpW, hc, _⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton ho (singleton_subset_iff.mpr hp)
  obtain ⟨f, hf, _, hoff, hone⟩ := coarse_cut N B p W hW (hpW (mem_singleton p))
  refine ⟨f, hf, (closure_mono ?_).trans hc, hone⟩
  intro x hx
  exact by_contra fun h => hx (hoff x h)

theorem native_compact_atlas_admits_smooth_scalar_splitting :
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (N : NativeAtlasData M) (_B : NativeAtlasLaws N) (U : N.Chart → Set M),
    (∀ i, IsOpen (U i)) → (∀ p, ∃ i, p ∈ U i) →
    ∀ P : (M → ℝ) → Prop, P (fun _ => 0) →
      (∀ f g, SmoothScalar N f → SmoothScalar N g → P f → P g → P (fun x => f x + g x)) →
      (∀ i f, SmoothScalar N f → tsupport f ⊆ U i → P f) → P (fun _ => 1) := by
  classical
  intro M _ _ _ N B U ho hc P hzero hadd hlocal
  choose i hi using hc
  choose f hf hs hone using fun p => small_cut N B p (U (i p)) (ho _) (hi p)
  have plateau (p : M) : ∃ V : Set M, V ⊆ {x | f p x = 1} ∧ IsOpen V ∧ p ∈ V :=
    mem_nhds_iff.mp (show {x | f p x = 1} ∈ 𝓝 p from hone p)
  choose V hV hVo hpV using plateau
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun p _ => mem_iUnion.mpr ⟨p, hpV p⟩)
  have finite_split (K : Finset M) : ∀ v : M → ℝ, SmoothScalar N v →
      (∀ x, x ∉ ⋃ p ∈ K, V p → v x = 0) → P v := by
    induction K using Finset.induction_on with
    | empty =>
      intro v _ h
      rw [show v = fun _ => 0 from funext fun x => h x (by simp)]
      exact hzero
    | @insert p K _ ih =>
      intro v hv h
      have hl : SmoothScalar N (fun x => f p x * v x) :=
        fun j => (hf p j).mul (hv j)
      have hr : SmoothScalar N (fun x => (1 - f p x) * v x) :=
        fun j => (contDiffOn_const.sub (hf p j)).mul (hv j)
      have pl := hlocal (i p) _ hl ((tsupport_mul_subset_left (f := f p) (g := v)).trans (hs p))
      have pr := ih _ hr (by
        intro x hx
        by_cases hxv : x ∈ V p
        · rw [show f p x = 1 from hV p hxv, sub_self, zero_mul]
        · rw [h x (by rw [Finset.set_biUnion_insert]; exact fun h' => h'.elim hxv hx), mul_zero])
      have eq : (fun x => f p x * v x + (1 - f p x) * v x) = v := by
        funext x
        ring
      exact eq ▸ hadd _ _ hl hr pl pr
  exact finite_split J _ (fun _ => contDiffOn_const) fun x hx => (hx (hJ (mem_univ x))).elim

private theorem checkedExpected :
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (N : NativeAtlasData M) (_B : NativeAtlasLaws N) (U : N.Chart → Set M),
    (∀ i, IsOpen (U i)) → (∀ p, ∃ i, p ∈ U i) →
    ∀ P : (M → ℝ) → Prop, P (fun _ => 0) →
      (∀ f g, SmoothScalar N f → SmoothScalar N g → P f → P g → P (fun x => f x + g x)) →
      (∀ i f, SmoothScalar N f → tsupport f ⊆ U i → P f) → P (fun _ => 1) := native_compact_atlas_admits_smooth_scalar_splitting

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactAtlasAdmitsSmoothScalarSplitting
