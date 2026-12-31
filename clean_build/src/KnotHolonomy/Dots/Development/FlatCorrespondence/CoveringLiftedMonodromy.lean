import KnotHolonomy.Dots.Development.FlatCorrespondence.DiscreteBundleTransport

/-! Actual lifted maps give fixed covering monodromy, including explicit based whiskers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Topology Bundle Filter unitInterval
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {X Y F ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (A : FiberBundleCore ι X (DiscretePrimitiveFiber F))

/-- A genuine continuous lift of a map is preserved by actual mapped-path monodromy. -/
theorem discreteMonodromy_map_lift (f : C(Y, X)) (s : C(Y, A.TotalSpace))
    (hs : A.proj ∘ s = f) {a z : Y} (γ : Path.Homotopic.Quotient a z) :
    discreteMonodromyValue A (Path.Homotopic.Quotient.map γ f) (discreteBundleValue A (s a)) =
      discreteBundleValue A (s z) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  have he := discretePathLift_unique A (γ.map f.continuous) (discreteBundleValue A (s a))
    (fun t => s (γ t)) (s.continuous.comp γ.continuous)
    (fun t => congrFun hs (γ t)) (by
      rw [γ.source]
      exact (congrArg Subtype.val (discreteFiberPoint_value A
        (⟨s a, congrFun hs a⟩ : A.proj ⁻¹' {f a}))).symm)
  rw [← Path.Homotopic.Quotient.mk_map, discreteMonodromyValue_path, ← he]
  change discreteBundleValue A (s (γ 1)) = discreteBundleValue A (s z)
  rw [γ.target]

/-- A genuine lifted loop determines an actual fixed point in its native base fiber. -/
theorem discreteMonodromy_map_loop_fixed (f : C(Y, X)) (s : C(Y, A.TotalSpace))
    (hs : A.proj ∘ s = f) (a : Y) (γ : FundamentalGroup Y a) :
    (discreteBundleCovering A).monodromy (Path.Homotopic.Quotient.map γ f)
      (discreteFiberPoint A (f a) (discreteBundleValue A (s a))) =
      discreteFiberPoint A (f a) (discreteBundleValue A (s a)) := by
  rw [← discreteFiberPoint_value A ((discreteBundleCovering A).monodromy (Path.Homotopic.Quotient.map γ f)
    (discreteFiberPoint A (f a) (discreteBundleValue A (s a))))]
  exact congrArg (discreteFiberPoint A (f a)) (discreteMonodromy_map_lift A f s hs γ)

/-- Changing basepoint of an actually fixed loop uses its supplied actual path;
there is no implicit peripheral or orientation identification. -/
theorem coveringMonodromy_whisker_fixed {T : Type*} [TopologicalSpace T]
    {projMap : T → X} (hπ : IsCoveringMap projMap) {b x : X}
    (η : Path.Homotopic.Quotient b x) (γ : FundamentalGroup X x) (e : projMap ⁻¹' {x})
    (he : hπ.monodromy γ e = e) :
    hπ.monodromy ((η.trans γ).trans η.symm) (hπ.monodromy η.symm e) =
      hπ.monodromy η.symm e := by
  have hc : hπ.monodromy η (hπ.monodromy η.symm e) = e := by
    rw [← IsCoveringMap.monodromy_trans_apply, Path.Homotopic.Quotient.symm_trans,
      IsCoveringMap.monodromy_refl]
    rfl
  rw [IsCoveringMap.monodromy_trans_apply, IsCoveringMap.monodromy_trans_apply, hc, he]

end KnotHolonomy.Dots.Development.FlatCorrespondence
