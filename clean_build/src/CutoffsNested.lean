import CutoffsDeck

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
open Function Set Filter MeasureTheory
open scoped Topology BigOperators ContDiff ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2
namespace P038.Cutoffs
section ZeroExtension
variable {d : ℕ}
local notation "X" => NativeE d

theorem cutoff_zero_of_out {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → F} {Q : Set X} (hQf : tsupport f ⊆ Q)
    {x : X} (hx : x ∉ Q) : f x = 0 := by
  by_contra hn
  exact hx (hQf (subset_tsupport f hn))

theorem deriv_zero_of_out {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → F} {Q : Set X} (hQf : tsupport f ⊆ Q)
    (n : ℕ) (x : X) (hx : x ∉ Q) : iteratedFDeriv ℝ n f x = 0 := by
  have hs := (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := f) n).trans hQf
  exact cutoff_zero_of_out hs hx

theorem zeroExtend_exact {D Q : Set X} (hD : IsOpen D) (hQ : IsCompact Q) (hQD : Q ⊆ D)
    (τ : X → ℝ) (hτ : ContDiff ℝ ∞ τ) (hτQ : tsupport τ ⊆ Q) (r m : ℕ)
    (v : X → NativeE r) (hv : ContDiffOn ℝ (m : ℕ∞) v D) :
    let z : X → NativeE r := D.indicator (fun x => τ x • v x)
    ContDiff ℝ (m : ℕ∞) z ∧ tsupport z ⊆ Q ∧
    (∀ n ≤ m, ∀ x ∈ D,
      iteratedFDeriv ℝ n z x = iteratedFDerivWithin ℝ n (fun y => τ y • v y) D x) ∧
    (∀ n ≤ m, ∀ x ∉ Q, iteratedFDeriv ℝ n z x = 0) := by
  classical
  intro z
  have hEq : Set.EqOn z (fun x => τ x • v x) D := by
    intro x hx
    exact Set.indicator_of_mem hx _
  have h0 (x : X) (hx : x ∉ Q) : z x = 0 := by
    by_cases h : x ∈ D
    · rw [hEq h]
      change τ x • v x = 0
      exact (congrArg (fun c : ℝ => c • v x) (cutoff_zero_of_out hτQ hx)).trans
        (zero_smul ℝ (v x))
    · exact Set.indicator_of_notMem h _
  have hzs : tsupport z ⊆ Q := by
    apply closure_minimal _ hQ.isClosed
    intro x hx
    by_contra hn
    exact hx (h0 x hn)
  refine ⟨?_,hzs,?_,fun n _ x hx => deriv_zero_of_out hzs n x hx⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : x ∈ D
    · have hg : ContDiffOn ℝ (m : ℕ∞) (fun y => τ y • v y) D :=
        ((hτ.of_le (by simp)).contDiffOn).smul hv
      exact (hg.contDiffAt (hD.mem_nhds h)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hD.mem_nhds h) fun y hy => hEq hy)
    · have hxQ : x ∉ Q := fun hxQ => h (hQD hxQ)
      have hg : z =ᶠ[𝓝 x] (fun _ : X => (0 : NativeE r)) :=
        Filter.mem_of_superset (hQ.isClosed.isOpen_compl.mem_nhds hxQ) fun y hy => h0 y hy
      exact contDiffAt_const.congr_of_eventuallyEq hg
  · intro n hn x hx
    calc
      iteratedFDeriv ℝ n z x = iteratedFDerivWithin ℝ n z D x :=
        (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := z) n hD hx).symm
      _ = _ := iteratedFDerivWithin_congr hEq hx n


end ZeroExtension

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]

/-- A produced compact chart cutoff, including its actual support carrier and
plateau neighborhood. No field is an external source hypothesis. -/
structure NativeCutoff (A : NativeAtlasData M) (i : A.Chart) (K : Set A.Model) where
  value : A.Model → ℝ
  carrier : Set A.Model
  plateau : Set A.Model
  compact_carrier : IsCompact carrier
  carrier_subset : carrier ⊆ A.domain i
  open_plateau : IsOpen plateau
  contains : K ⊆ plateau
  plateau_subset : plateau ⊆ carrier
  smooth : ContDiff ℝ ∞ value
  support_subset : tsupport value ⊆ carrier
  range : ∀ x, 0 ≤ value x ∧ value x ≤ 1
  one : ∀ x ∈ plateau, value x = 1
  invariant : ∀ g : ZMod (A.order i), ∀ x ∈ A.domain i,
    value (A.deck i g x) = value x

theorem nativeCutoff_nonempty (A : NativeAtlasData M) (i : A.Chart)
    (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i) :
    Nonempty (NativeCutoff A i K) := by
  obtain ⟨χ,C,N,hC,hCU,hN,hKN,hNC,hs,hsp,hr,h1,hinv⟩ := nativeInvariantCutoff A i K hK hKU
  exact ⟨⟨χ,C,N,hC,hCU,hN,hKN,hNC,hs,hsp,hr,h1,hinv⟩⟩

def nativeCutoff (A : NativeAtlasData M) (i : A.Chart)
    (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i) : NativeCutoff A i K :=
  Classical.choice (nativeCutoff_nonempty A i K hK hKU)

structure NestedCutoffs (A : NativeAtlasData M) (i : A.Chart) (K : Set A.Model) where
  inner : NativeCutoff A i K
  middle : NativeCutoff A i inner.carrier
  outer : NativeCutoff A i middle.carrier

/-- Three cutoffs from the same original chart and finite deck action. -/
def nestedCutoffs (A : NativeAtlasData M) (i : A.Chart)
    (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i) : NestedCutoffs A i K :=
  let c0 := nativeCutoff A i K hK hKU
  let c1 := nativeCutoff A i c0.carrier c0.compact_carrier c0.carrier_subset
  let c2 := nativeCutoff A i c1.carrier c1.compact_carrier c1.carrier_subset
  ⟨c0,c1,c2⟩

theorem NestedCutoffs.actual_nested_supports {A : NativeAtlasData M} {i : A.Chart}
    {K : Set A.Model} (c : NestedCutoffs A i K) :
    tsupport c.inner.value ⊆ c.middle.plateau ∧
      tsupport c.middle.value ⊆ c.outer.plateau ∧
      c.inner.carrier ⊆ c.middle.carrier ∧
      c.middle.carrier ⊆ c.outer.carrier ∧
      K ⊆ c.outer.carrier := by
  refine ⟨c.inner.support_subset.trans c.middle.contains,
    c.middle.support_subset.trans c.outer.contains,
    c.middle.contains.trans c.middle.plateau_subset,
    c.outer.contains.trans c.outer.plateau_subset, ?_⟩
  exact c.inner.contains.trans (c.inner.plateau_subset.trans
    (c.middle.contains.trans (c.middle.plateau_subset.trans
      (c.outer.contains.trans c.outer.plateau_subset))))

theorem NativeCutoff.zeroExtension {A : NativeAtlasData M} {i : A.Chart}
    {K : Set A.Model} (c : NativeCutoff A i K) (r m : ℕ)
    (v : A.Model → NativeE r) (hv : ContDiffOn ℝ (m : ℕ∞) v (A.domain i)) :
    let z : A.Model → NativeE r := (A.domain i).indicator (fun x => c.value x • v x)
    ContDiff ℝ (m : ℕ∞) z ∧ tsupport z ⊆ c.carrier ∧
      (∀ n ≤ m, ∀ x ∈ A.domain i,
        iteratedFDeriv ℝ n z x =
          iteratedFDerivWithin ℝ n (fun y => c.value y • v y) (A.domain i) x) ∧
      (∀ n ≤ m, ∀ x ∉ c.carrier, iteratedFDeriv ℝ n z x = 0) :=
  zeroExtend_exact (A.domain_open i) c.compact_carrier c.carrier_subset
    c.value c.smooth c.support_subset r m v hv

theorem NativeCutoff.derivative_support {A : NativeAtlasData M} {i : A.Chart}
    {K : Set A.Model} (c : NativeCutoff A i K) (m : ℕ) :
    tsupport (iteratedFDeriv ℝ m c.value) ⊆ c.carrier :=
  (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := c.value) m).trans c.support_subset

theorem NestedCutoffs.derivative_inside_outer {A : NativeAtlasData M} {i : A.Chart}
    {K : Set A.Model} (c : NestedCutoffs A i K) (m : ℕ) (x : A.Model)
    (hx : x ∈ tsupport (iteratedFDeriv ℝ m c.inner.value)) : c.outer.value x = 1 := by
  exact c.outer.one x
    (c.outer.contains (c.actual_nested_supports.2.2.1 (c.inner.derivative_support m hx)))

end P038.Cutoffs
