import KnotHolonomy.ProofExecution20261113.S4FundamentalConnectionCoordinates
import KnotHolonomy.ProofExecution20261113.ModelFourLieBracketDifferentiation
import KnotHolonomy.ProofExecution20261113.S4NativeGlobalCurvature

noncomputable section
open Set Function Filter Bundle Manifold
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace KnotHolonomy.ProofExecution20261113.S4FundamentalGaugeCoordinateCurvature

universe u

private abbrev S4 := S4StereographicMetric.S4
private abbrev H2 := ASDSectors.SU2Model
private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Field := S4NativeGlobalCurvature.SmoothField
local notation "act" => S4NativeSpinBundles.matrixActionComplex

run_cmd do let err ← IO.getStderr; err.putStrLn "B195:BEGIN:NOT_PASS"; err.flush

private theorem real_matrix_action (m : Mat2) (z : H2) :
    S4NativeSpinBundles.matrixActionReal m z = act m z := by
  exact (S4NativeSpinBundles.matrixActionCLM_values m z).2.trans
    (S4NativeSpinBundles.matrixActionCLM_values m z).1.symm

private theorem matrix_action_mul (m n : Mat2) (z : H2) :
    act m (act n z) = act (m * n) z := by
  simp only [(S4NativeSpinBundles.matrixActionCLM_values _ _).1,
    S4NativeSpinBundles.matrixAction, Matrix.mulVec_mulVec]

private theorem matrix_action_smooth (m : S4 → Mat2) (z : S4 → H2) (p : S4)
    (hm : ContMDiffAt (𝓡 4) 𝓘(ℝ, Mat2) ∞ m p)
    (hz : ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞ z p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞ (fun q => act (m q) (z q)) p := by
  have hl : ContMDiffAt (𝓡 4) 𝓘(ℝ, H2 →L[ℝ] H2) ∞
      (fun q => S4NativeSpinBundles.matrixActionReal (m q)) p :=
    S4NativeSpinBundles.matrixActionReal.contDiff.contMDiff.contMDiffAt.comp p hm
  simpa only [real_matrix_action] using hl.clm_apply hz

private theorem differentiable_in_chart {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : S4 → F) (p : S4) (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, F) f p) :
    DifferentiableAt ℝ (f ∘ (extChartAt (𝓡 4) p).symm) (extChartAt (𝓡 4) p p) := by
  have h := ((mdifferentiableAt_iff f p).mp hf).2
  rw [(𝓡 4).range_eq_univ, differentiableWithinAt_univ] at h
  exact h

private theorem derivative_in_chart {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : S4 → F) (p : S4) (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, F) f p)
    (v : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) f p v =
      fderiv ℝ (f ∘ (extChartAt (𝓡 4) p).symm) (extChartAt (𝓡 4) p p) v := by
  rw [hf.mvfderiv, (𝓡 4).range_eq_univ, fderivWithin_univ]
  rfl

private theorem matrix_action_derivative (m : S4 → Mat2) (z : S4 → H2) (p : S4)
    (hm : ContMDiffAt (𝓡 4) 𝓘(ℝ, Mat2) ∞ m p)
    (hz : ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞ z p) (v : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) (fun q => act (m q) (z q)) p v =
      act (mvfderiv (𝓡 4) m p v) (z p) + act (m p) (mvfderiv (𝓡 4) z p v) := by
  let φ := extChartAt (𝓡 4) p
  let ξ := φ p
  let mChart := m ∘ φ.symm
  let zChart := z ∘ φ.symm
  have hmDiff := hm.mdifferentiableAt (by simp)
  have hzDiff := hz.mdifferentiableAt (by simp)
  have hact := (matrix_action_smooth m z p hm hz).mdifferentiableAt (by simp)
  rw [derivative_in_chart _ p hact v, derivative_in_chart m p hmDiff v,
    derivative_in_chart z p hzDiff v]
  have hmChart : DifferentiableAt ℝ mChart ξ := differentiable_in_chart m p hmDiff
  have hzChart : DifferentiableAt ℝ zChart ξ := differentiable_in_chart z p hzDiff
  have h := (S4NativeSpinBundles.matrixActionReal.hasFDerivAt.comp
    ξ hmChart.hasFDerivAt).clm_apply hzChart.hasFDerivAt
  have hv := congrArg (fun L => L v) h.fderiv
  have hmValue : mChart ξ = m p := congrArg m (extChartAt_to_inv p)
  have hzValue : zChart ξ = z p := congrArg z (extChartAt_to_inv p)
  rw [Function.comp_apply, hmValue, hzValue] at hv
  change fderiv ℝ (fun y => act (mChart y) (zChart y)) ξ v =
    act (fderiv ℝ mChart ξ v) (z p) + act (m p) (fderiv ℝ zChart ξ v)
  simpa only [Function.comp_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, real_matrix_action,
    add_comm] using hv

private theorem derivative_eq_of_germ {p : S4} {f g : S4 → H2} (h : f =ᶠ[𝓝 p] g) :
    mvfderiv (𝓡 4) f p = mvfderiv (𝓡 4) g p := by
  have hd := h.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, H2))
  ext v
  simp [mvfderiv, hd, NormedSpace.fromTangentSpace, tangentSpaceCastModel,
    tangentSpaceCast]

run_cmd do let err ← IO.getStderr; err.putStrLn "B195:MATRIX_PRODUCT_RULE:NOT_PASS"; err.flush

private theorem coordinate_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (s : (q : S4) → E.Fiber q)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (s q)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞
      (fun q => (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ q (s q)) p := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  have hc := (e.contMDiffAt_section_iff (IB := 𝓡 4) hp).mp hs
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact e.continuousLinearMapAt_apply_of_mem ℂ hq (s q)

private theorem gamma_along_smooth (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) H2 E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞) (a p : S4)
    (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) (V : Field) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, Mat2) ∞
      (fun q => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (V q)) p := by
  let base := (S4LocalTwistedCharts.fundamentalChart E a).baseSet
  let proj := fun t : TangentBundle (𝓡 4) S4 => t.proj
  let lift := fun q : S4 => (⟨q, V q⟩ : TangentBundle (𝓡 4) S4)
  have hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ lift := V.contMDiff
  have hproj : Continuous proj :=
    FiberBundle.continuous_proj (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
      (TangentSpace (𝓡 4) : S4 → Type)
  have hopen : IsOpen (proj ⁻¹' base) :=
    (S4LocalTwistedCharts.fundamentalChart E a).open_baseSet.preimage hproj
  have hmem : lift p ∈ proj ⁻¹' base := hp
  have hγ := (S4FundamentalConnectionCoordinates.fundamental_gamma_smooth E A hA a
    (lift p) hmem).contMDiffAt (hopen.mem_nhds hmem)
  exact hγ.comp p hV.contMDiffAt

run_cmd do let err ← IO.getStderr; err.putStrLn "B195:LOCAL_REGULARITY:NOT_PASS"; err.flush

/-- The curvature commutator of the original connection in its fundamental chart. -/
theorem fundamental_gauge_cartan_coordinate :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
      (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
      (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
        ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
          (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
        ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
          A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q)
      (a p : S4StereographicMetric.S4)
      (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
      (X Y : S4NativeGlobalCurvature.SmoothField)
      (σ : (q : S4StereographicMetric.S4) → E.Fiber q)
      (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (σ q))),
    let chart := S4LocalTwistedCharts.fundamentalChart E a;
    let γX := fun q : S4StereographicMetric.S4 =>
      S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (X q);
    let γY := fun q : S4StereographicMetric.S4 =>
      S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (Y q);
    let bracket := _root_.VectorField.mlieBracket (𝓡 4)
      (fun q : S4StereographicMetric.S4 => X q) (fun q : S4StereographicMetric.S4 => Y q) p;
    chart.continuousLinearMapAt ℂ p
        (A (fun q => A σ q (Y q)) p (X p) -
          A (fun q => A σ q (X q)) p (Y p) - A σ p bracket) =
      S4NativeSpinBundles.matrixActionComplex
        (mvfderiv (𝓡 4) γY p (X p) - mvfderiv (𝓡 4) γX p (Y p) -
          S4FundamentalConnectionCoordinates.fundamentalGamma E A a p bracket +
          γX p * γY p - γY p * γX p)
        (chart.continuousLinearMapAt ℂ p (σ p)) := by
  intro E A hA hC a p hp X Y σ hσ chart γX γY bracket
  let coord (s : (q : S4) → E.Fiber q) : S4 → H2 :=
    fun q => chart.continuousLinearMapAt ℂ q (s q)
  let γ (V : Field) : S4 → Mat2 :=
    fun q => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (V q)
  let derivativeAlong (V : Field) : (q : S4) → E.Fiber q := fun q => A σ q (V q)
  let jet (V : Field) : S4 → H2 := fun q => mvfderiv (𝓡 4) (coord σ) q (V q)
  let matrixTerm (V : Field) : S4 → H2 := fun q => act (γ V q) (coord σ q)
  have hσ' : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) (∞ + 1)
      (fun q => Bundle.TotalSpace.mk' H2 q (σ q)) Set.univ := by
    simpa using hσ.contMDiffOn
  have hAσ := contMDiffOn_univ.mp (hA.contMDiff.contMDiff hσ')
  have hsmooth (V : Field) : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q => Bundle.TotalSpace.mk' H2 q (derivativeAlong V q)) :=
    hAσ.clm_bundle_apply V.contMDiff
  have hcoord : ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞ (coord σ) p :=
    coordinate_smooth_at E a p hp σ hσ.contMDiffAt
  have hγ (V : Field) : ContMDiffAt (𝓡 4) 𝓘(ℝ, Mat2) ∞ (γ V) p :=
    gamma_along_smooth E A hA a p hp V
  have hmatrix (V : Field) : ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞ (matrixTerm V) p :=
    matrix_action_smooth (γ V) (coord σ) p (hγ V) hcoord
  have expand (s : (q : S4) → E.Fiber q)
      (hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
        (fun q => Bundle.TotalSpace.mk' H2 q (s q)))
      (q : S4) (hq : q ∈ chart.baseSet) (v : TangentSpace (𝓡 4) q) :
      chart.continuousLinearMapAt ℂ q (A s q v) =
        mvfderiv (𝓡 4) (coord s) q v +
          act (S4FundamentalConnectionCoordinates.fundamentalGamma E A a q v) (coord s q) :=
    S4FundamentalConnectionCoordinates.fundamental_actual_coordinate_expansion
      E A hC a chart.baseSet chart.open_baseSet (Subset.rfl) s hs.contMDiffOn q hq v
  have innerGerm (V : Field) :
      coord (derivativeAlong V) =ᶠ[𝓝 p] (fun q => jet V q + matrixTerm V q) := by
    filter_upwards [chart.open_baseSet.mem_nhds hp] with q hq
    exact expand σ hσ q hq (V q)
  have hjet (V : Field) : ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞ (jet V) p := by
    have hx : ContMDiffAt (𝓡 4) 𝓘(ℝ, H2) ∞ (coord (derivativeAlong V)) p :=
      coordinate_smooth_at E a p hp _ (hsmooth V).contMDiffAt
    apply (hx.sub (hmatrix V)).congr_of_eventuallyEq
    filter_upwards [innerGerm V] with q hq
    rw [hq, add_sub_cancel_right]
  have nested (V W : Field) :
      chart.continuousLinearMapAt ℂ p (A (derivativeAlong W) p (V p)) =
        (mvfderiv (𝓡 4) (jet W) p (V p) +
          (act (mvfderiv (𝓡 4) (γ W) p (V p)) (coord σ p) +
            act (γ W p) (jet V p))) + act (γ V p) (jet W p + matrixTerm W p) := by
    calc
      _ = mvfderiv (𝓡 4) (coord (derivativeAlong W)) p (V p) +
        act (γ V p) (coord (derivativeAlong W) p) :=
        expand (derivativeAlong W) (hsmooth W) p hp (V p)
      _ = _ := by
        have hgerm := derivative_eq_of_germ (innerGerm W)
        have hsplit := mvfderiv_fun_add
          ((hjet W).mdifferentiableAt (by simp)) ((hmatrix W).mdifferentiableAt (by simp))
        have hproduct : mvfderiv (𝓡 4) (matrixTerm W) p (V p) =
            act (mvfderiv (𝓡 4) (γ W) p (V p)) (coord σ p) +
              act (γ W p) (jet V p) :=
          matrix_action_derivative (γ W) (coord σ) p (hγ W) hcoord (V p)
        rw [hgerm, hsplit, _root_.add_apply, hproduct, (innerGerm W).self_of_nhds]
  have hbracket : mvfderiv (𝓡 4) (coord σ) p bracket =
      mvfderiv (𝓡 4) (jet Y) p (X p) - mvfderiv (𝓡 4) (jet X) p (Y p) :=
    ModelFourLieBracketDifferentiation.mvfderiv_apply_mlieBracket
      (coord σ) (fun q : S4 => X q) (fun q : S4 => Y q) p hcoord
      X.contMDiff.contMDiffAt Y.contMDiff.contMDiffAt
  change chart.continuousLinearMapAt ℂ p
      (A (derivativeAlong Y) p (X p) - A (derivativeAlong X) p (Y p) - A σ p bracket) =
    act (mvfderiv (𝓡 4) (γ Y) p (X p) - mvfderiv (𝓡 4) (γ X) p (Y p) -
      S4FundamentalConnectionCoordinates.fundamentalGamma E A a p bracket +
      γ X p * γ Y p - γ Y p * γ X p) (coord σ p)
  rw [map_sub, map_sub, nested X Y, nested Y X, expand σ hσ p hp bracket, hbracket]
  simp only [matrixTerm, map_sub, map_add, _root_.sub_apply,
    _root_.add_apply, matrix_action_mul]
  abel

run_cmd do let err ← IO.getStderr; err.putStrLn "B195:SOURCE_EOF:NOT_PASS"; err.flush

end KnotHolonomy.ProofExecution20261113.S4FundamentalGaugeCoordinateCurvature
