import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Bases

/-! Continuous local representatives of one a.e. class glue uniquely on
an open set. The overlap equality is pointwise, derived from positivity of
open sets. The final a.e. equality uses an actual countable subcover.
No measurability assumption on the initially supplied function is needed. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology

namespace KnotHolonomy.ContractRevision20261020.NativeContinuousRepresentatives

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [T2Space Y] [Inhabited Y]
  (μ : Measure X) [Measure.IsOpenPosMeasure μ]

/-- One continuous representative on the whole actual open set, obtained
from local representatives of the SAME a.e. class. -/
theorem nativeContinuousRepresentative_glue
    (U : Set X) (f : X → Y)
    (hlocal : ∀ x : U, ∃ V : Set X, IsOpen V ∧ x.val ∈ V ∧ V ⊆ U ∧
      ∃ g : X → Y, Continuous g ∧ f =ᵐ[μ.restrict V] g) :
    ∃ g : X → Y, ContinuousOn g U ∧ f =ᵐ[μ.restrict U] g := by
  classical
  choose V hV hxV hVU g hg hfg using hlocal
  have hpair (x y : U) : EqOn (g x) (g y) (V x ∩ V y) := by
    have hx : f =ᵐ[μ.restrict (V x ∩ V y)] g x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hfg x)
    have hy : f =ᵐ[μ.restrict (V x ∩ V y)] g y :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hfg y)
    exact Measure.eqOn_open_of_ae_eq (hx.symm.trans hy) ((hV x).inter (hV y))
      (hg x).continuousOn (hg y).continuousOn
  let greg : X → Y := fun z => if hz : z ∈ U then g ⟨z,hz⟩ z else default
  have heq (x : U) : EqOn greg (g x) (V x) := by
    intro z hz
    have hzU := hVU x hz
    change (if h : z ∈ U then g ⟨z,h⟩ z else default) = g x z
    rw [dif_pos hzU]
    exact hpair ⟨z,hzU⟩ x ⟨hxV ⟨z,hzU⟩,hz⟩
  have hgreg : ContinuousOn greg U := by
    apply continuousOn_of_locally_continuousOn
    intro x hx
    let xu : U := ⟨x,hx⟩
    exact ⟨V xu,hV xu,hxV xu,
      ((hg xu).continuousOn.congr (heq xu)).mono inter_subset_right⟩
  have hAE (x : U) : f =ᵐ[μ.restrict (V x)] greg := by
    filter_upwards [hfg x,ae_restrict_mem (hV x).measurableSet] with z hz hzV
    exact hz.trans (heq x hzV).symm
  have hcover : (⋃ x : U, V x) = U := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hz
      exact hVU x hx
    · intro hz
      exact Set.mem_iUnion.mpr ⟨⟨z,hz⟩,hxV ⟨z,hz⟩⟩
  obtain ⟨T,hTcount,hTcover⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
  refine ⟨greg,hgreg,?_⟩
  rw [← hcover,← hTcover]
  exact (ae_eq_restrict_biUnion_iff V hTcount f greg).mpr (fun x _ => hAE x)

/-- Two continuous representatives of that same class agree pointwise
everywhere in the open set, including their previously unspecified null sets. -/
theorem nativeContinuousRepresentative_unique
    (U : Set X) (hU : IsOpen U) (f g h : X → Y)
    (hg : ContinuousOn g U) (hh : ContinuousOn h U)
    (hfg : f =ᵐ[μ.restrict U] g) (hfh : f =ᵐ[μ.restrict U] h) :
    EqOn g h U :=
  Measure.eqOn_open_of_ae_eq (hfg.symm.trans hfh) hU hg hh

end KnotHolonomy.ContractRevision20261020.NativeContinuousRepresentatives
