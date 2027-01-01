import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeMetricPairCalculus

/-!
Actual scalar directional derivatives in a fixed original manifold chart.
The coordinate representation is used only through a genuine neighborhood
equality. Its smoothness and that of the actual original vector field imply
smoothness of the original manifold directional derivative.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A true coordinate germ gives the original scalar manifold derivative,
in the same fixed chart and on the same actual vector value. -/
theorem nativeScalar_mvfderiv_of_chart_germ (a q : M)
    (hq : q ∈ (extChartAt (𝓡 n) a).source)
    (f : M → ℝ) (F : Model n → ℝ)
    (X : VectorField (n := n) (M := M))
    (hF : DifferentiableAt ℝ F ((extChartAt (𝓡 n) a) q))
    (he : f =ᶠ[𝓝 q] F ∘ (extChartAt (𝓡 n) a)) :
    mvfderiv (𝓡 n) f q (X q) =
      fderiv ℝ F ((extChartAt (𝓡 n) a) q)
        (chartVector a X ((extChartAt (𝓡 n) a) q)) := by
  have hd : mvfderiv (𝓡 n) f q =
      mvfderiv (𝓡 n) (F ∘ (extChartAt (𝓡 n) a)) q := by
    unfold mvfderiv
    rw [he.mfderiv_eq]
    ext v
    rfl
  have hqc : q ∈ (chartAt (Model n) a).source := by
    simpa only [extChartAt_source] using hq
  have hchart : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Model n)
      (extChartAt (𝓡 n) a) q := mdifferentiableAt_extChartAt hqc
  rw [hd, mvfderiv_comp_apply q hF.mdifferentiableAt hchart, mvfderiv_eq_fderiv]
  have hiq : (extChartAt (𝓡 n) a).symm ((extChartAt (𝓡 n) a) q) = q :=
    (extChartAt (𝓡 n) a).left_inv hq
  unfold chartVector
  rw [hiq]
  rfl

theorem nativeScalar_chart_germ (a q : M)
    (hq : q ∈ (extChartAt (𝓡 n) a).source) (f : M → ℝ) :
    f =ᶠ[𝓝 q] (f ∘ (extChartAt (𝓡 n) a).symm) ∘ (extChartAt (𝓡 n) a) := by
  filter_upwards [extChartAt_source_mem_nhds' hq] with x hx
  simp only [Function.comp_def, (extChartAt (𝓡 n) a).left_inv hx]

theorem nativeScalar_chart_pullback_contDiffAt (a q : M)
    (hq : q ∈ (extChartAt (𝓡 n) a).source) (f : M → ℝ)
    (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f q) :
    ContDiffAt ℝ ∞ (f ∘ (extChartAt (𝓡 n) a).symm)
      ((extChartAt (𝓡 n) a) q) := by
  have hz := (extChartAt (𝓡 n) a).map_source hq
  have hiq : (extChartAt (𝓡 n) a).symm ((extChartAt (𝓡 n) a) q) = q :=
    (extChartAt (𝓡 n) a).left_inv hq
  have hf' : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f
      ((extChartAt (𝓡 n) a).symm ((extChartAt (𝓡 n) a) q)) := by
    rw [hiq]
    exact hf
  have hinv :=
    (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) a hz).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)
  exact (hf'.comp _ hinv).contDiffAt

/-- Directional differentiation preserves local smoothness for the original
scalar manifold derivative and the original locally smooth vector field.
No locally selected derivative or replacement field appears in the result. -/
theorem nativeScalar_directionalDerivative_contMDiffAt (f : M → ℝ)
    (X : VectorField (n := n) (M := M)) (q : M)
    (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f q)
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => mvfderiv (𝓡 n) f x (X x)) q := by
  let e := extChartAt (𝓡 n) q
  let F : Model n → ℝ := f ∘ e.symm
  have hF : ContDiffAt ℝ ∞ F (e q) :=
    nativeScalar_chart_pullback_contDiffAt q q (mem_extChartAt_source q) f hf
  have hX' : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      (e.symm (e q)) := by
    simpa only [e, extChartAt_to_inv] using hX
  have hcoord : ContDiffAt ℝ ∞ (chartVector q X) (e q) :=
    chartVector_contDiffAt q X _ (mem_extChartAt_target q) hX'
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ F) (e q) :=
    hF.fderiv_right (by simp)
  have hlocal : ContDiffAt ℝ ∞
      (fun z => fderiv ℝ F z (chartVector q X z)) (e q) := hfd.clm_apply hcoord
  have hchart : ContMDiffAt (𝓡 n) 𝓘(ℝ, Model n) ∞ e q :=
    contMDiffAt_extChartAt
  have hD : ∀ᶠ z in 𝓝 (e q), DifferentiableAt ℝ F z := by
    filter_upwards [(hF.of_le (m := 1) (by simp)).eventually (by simp)] with z hz
    exact hz.differentiableAt (by simp)
  apply (hlocal.contMDiffAt.comp q hchart).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) q,
    hchart.continuousAt.eventually hD] with x hx hDx
  exact nativeScalar_mvfderiv_of_chart_germ q x hx f F X hDx
    (nativeScalar_chart_germ q x hx f)

/-- A component of the actual coordinate vector has the derivative obtained
by applying the same original coordinate projection to its vector derivative. -/
theorem chartVector_component_fderiv (a : M)
    (X : VectorField (n := n) (M := M)) (z ξ : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target)
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      ((extChartAt (𝓡 n) a).symm z)) (i : Fin n) :
    fderiv ℝ (fun w => chartVector a X w i) z ξ =
      (fderiv ℝ (chartVector a X) z ξ) i := by
  let L : Model n →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
  have h := L.hasFDerivAt.comp z
    ((chartVector_contDiffAt a X z hz hX).differentiableAt (by simp)).hasFDerivAt
  have hh : HasFDerivAt (fun w => chartVector a X w i)
      (L.comp (fderiv ℝ (chartVector a X) z)) z := by
    simpa only [L, Function.comp_def, innerSL_apply_apply,
      EuclideanSpace.basisFun_inner] using h
  rw [hh.fderiv]
  simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    EuclideanSpace.basisFun_inner]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
