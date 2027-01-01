import KnotHolonomy.ContractRevision20261020.NativeAdjointLocalProductRule
import KnotHolonomy.ContractRevision20261020.NativeAdjointDerivationMetric

/-!
The actual original Dref connection in a fixed original isometric adjoint
chart. Its coefficient operator is a genuine derivation of the SAME model
commutator, and hence is skew for the SAME Frobenius metric. The coefficient
operator is constructed from Dref; no metric-compatible replacement is chosen.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeWeakCurvatureConstruction NativeUniformCommutatorBound
open NativeAdjointChartIsometry NativeAdjointDerivationMetric
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

/-- Constant section in one fixed ORIGINAL adjoint trivialization. -/
def nativeAdjointFrameSection (a : ASDGeometry.Complement G) (T : AdjointModel) :
    Section E := by
  letI := J.fiberBundle; letI := J.vectorBundle
  exact fun q => (trivializationAt AdjointModel (Fiber E) a).symmL ℝ q T

theorem nativeAdjointFrameSection_contMDiffOn
    (a : ASDGeometry.Complement G) (T : AdjointModel) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
      (fun q => (⟨q,nativeAdjointFrameSection E J a T q⟩ :
        TotalSpace AdjointModel (Fiber E)))
      (trivializationAt AdjointModel (Fiber E) a).baseSet := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let e := trivializationAt AdjointModel (Fiber E) a
  intro q hq
  rw [e.contMDiffWithinAt_section _ hq]
  have hc : ContMDiffWithinAt (𝓡 4) 𝓘(ℝ,AdjointModel) ∞
      (fun _ : ASDGeometry.Complement G => T) e.baseSet q := contMDiffWithinAt_const
  apply hc.congr
  · intro x hx
    change (e ⟨x,e.symmL ℝ x T⟩).2 = T
    rw [e.symmL_apply (R := ℝ) hx]
    exact congrArg (fun p : ASDGeometry.Complement G × AdjointModel => p.2)
      (e.apply_mk_symm hx T)
  · change (e ⟨q,e.symmL ℝ q T⟩).2 = T
    rw [e.symmL_apply (R := ℝ) hq]
    exact congrArg (fun p : ASDGeometry.Complement G × AdjointModel => p.2)
      (e.apply_mk_symm hq T)

theorem nativeAdjointFrameSection_coordinate
    (a q : ASDGeometry.Complement G) :
    letI := J.fiberBundle; letI := J.vectorBundle
    ∀ (hq : q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet) (T : AdjointModel),
      (trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq
        (nativeAdjointFrameSection E J a T q) = T := by
  letI := J.fiberBundle; letI := J.vectorBundle
  intro hq T
  let e := trivializationAt AdjointModel (Fiber E) a
  change (e ⟨q,e.symmL ℝ q T⟩).2 = T
  rw [e.symmL_apply (R := ℝ) hq]
  exact congrArg (fun p : ASDGeometry.Complement G × AdjointModel => p.2)
    (e.apply_mk_symm hq T)

theorem nativeAdjointFrameSection_value
    (a q : ASDGeometry.Complement G) :
    letI := J.fiberBundle; letI := J.vectorBundle
    ∀ (hq : q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet) (T : Fiber E q),
      nativeAdjointFrameSection E J a
        ((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq T) q = T := by
  letI := J.fiberBundle; letI := J.vectorBundle
  intro hq T
  apply ((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq).injective
  exact nativeAdjointFrameSection_coordinate E J a q hq _

theorem nativeAdjointFrameSection_commutator
    (a q : ASDGeometry.Complement G) :
    letI := J.fiberBundle; letI := J.vectorBundle
    ∀ (hq : q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet) (T S : AdjointModel),
      nativeAdjointFrameSection E J a (actualCommutator SU2Model T S) q =
        actualCommutator (E.Fiber q)
          (nativeAdjointFrameSection E J a T q) (nativeAdjointFrameSection E J a S q) := by
  letI := J.fiberBundle; letI := J.vectorBundle
  intro hq T S
  apply ((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq).injective
  rw [nativeAdjointFrameSection_coordinate, chart_actualCommutator,
    nativeAdjointFrameSection_coordinate, nativeAdjointFrameSection_coordinate]

variable (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The original Dref derivative of constant local sections, as its actual
linear coefficient operator at the specified point and tangent direction. -/
def nativeAdjointChartConnection (a q : ASDGeometry.Complement G) :
    letI := J.fiberBundle; letI := J.vectorBundle
    (q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet) →
      TangentSpace (𝓡 4) q → (AdjointModel →ₗ[ℝ] AdjointModel) := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hq v
  let e := trivializationAt AdjointModel (Fiber E) a
  let U := e.continuousLinearEquivAt ℝ q hq
  have hs (T : AdjointModel) :=
    ((nativeAdjointFrameSection_contMDiffOn E J a T) q hq).contMDiffAt (e.open_baseSet.mem_nhds hq)
  refine {
    toFun := fun T => U (Dref.val (nativeAdjointFrameSection E J a T) q v)
    map_add' := ?_
    map_smul' := ?_ }
  · intro T S
    have hf : nativeAdjointFrameSection E J a (T+S) =
        nativeAdjointFrameSection E J a T + nativeAdjointFrameSection E J a S := by
      funext x
      exact (e.symmL ℝ x).map_add T S
    have hd := Dref.val.isCovariantDerivativeOnUniv.add
      ((hs T).mdifferentiableAt (by simp)) ((hs S).mdifferentiableAt (by simp))
    rw [hf,hd]
    simp only [ContinuousLinearMap.add_apply,map_add]
  · intro r T
    have hf : nativeAdjointFrameSection E J a (r • T) =
        r • nativeAdjointFrameSection E J a T := by
      funext x
      exact (e.symmL ℝ x).map_smul r T
    have hd := Dref.val.isCovariantDerivativeOnUniv.smul_const r
      ((hs T).mdifferentiableAt (by simp))
    rw [hf,hd]
    simp only [ContinuousLinearMap.smul_apply,map_smul,RingHom.id_apply]

theorem nativeAdjointChartConnection_apply (a q : ASDGeometry.Complement G) :
    letI := J.fiberBundle; letI := J.vectorBundle
    ∀ (hq : q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet)
      (v : TangentSpace (𝓡 4) q) (T : AdjointModel),
      nativeAdjointChartConnection E J Aref Dref a q hq v T =
        (trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq
          (Dref.val (nativeAdjointFrameSection E J a T) q v) := by
  letI := J.fiberBundle; letI := J.vectorBundle
  intro hq v T
  rfl

/-- The actual connection coefficient differentiates the actual bracket.
All local-section tests are discharged by the verified original Leibniz law. -/
theorem nativeAdjointChartConnection_derivation (a q : ASDGeometry.Complement G) :
    letI := J.fiberBundle; letI := J.vectorBundle
    ∀ (hq : q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet)
      (v : TangentSpace (𝓡 4) q) (T S : AdjointModel),
      nativeAdjointChartConnection E J Aref Dref a q hq v (actualCommutator SU2Model T S) =
        actualCommutator SU2Model (nativeAdjointChartConnection E J Aref Dref a q hq v T) S +
          actualCommutator SU2Model T (nativeAdjointChartConnection E J Aref Dref a q hq v S) := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hq v T S
  let e := trivializationAt AdjointModel (Fiber E) a
  let f := nativeAdjointFrameSection E J a
  have hs (R : AdjointModel) := nativeAdjointFrameSection_contMDiffOn E J a R
  have hsat (R : AdjointModel) := (hs R q hq).contMDiffAt (e.open_baseSet.mem_nhds hq)
  have hbr := originalAdjointCommutator_section_contMDiffAt E J (f T) (f S) q (hsat T) (hsat S)
  have he : ∀ᶠ x in 𝓝 q, f (actualCommutator SU2Model T S) x =
      actualCommutator (E.Fiber x) (f T x) (f S x) := by
    filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
    exact nativeAdjointFrameSection_commutator E J a x hx T S
  have hd := Dref.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hsat (actualCommutator SU2Model T S)).mdifferentiableAt (by simp))
    (hbr.mdifferentiableAt (by simp)) (by simp) he
  have hb := nativeAdjointCommutator_leibniz_on E J Aref Dref e.baseSet e.open_baseSet
    (f T) (f S) (hs T) (hs S) q hq v
  simp only [nativeAdjointChartConnection_apply]
  change (e.continuousLinearEquivAt ℝ q hq)
      (Dref.val (f (actualCommutator SU2Model T S)) q v) = _
  rw [hd,hb,map_add,chart_actualCommutator,chart_actualCommutator,
    nativeAdjointFrameSection_coordinate,nativeAdjointFrameSection_coordinate]

/-- Metric skewness of the SAME native Dref chart operator, derived from
its actual induced action rather than postulated as a connection property. -/
theorem nativeAdjointChartConnection_skew (a q : ASDGeometry.Complement G) :
    letI := J.fiberBundle; letI := J.vectorBundle
    ∀ (hq : q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet)
      (v : TangentSpace (𝓡 4) q) (T S : AdjointModel),
      ⟪nativeAdjointChartConnection E J Aref Dref a q hq v T,S⟫_ℝ +
        ⟪T,nativeAdjointChartConnection E J Aref Dref a q hq v S⟫_ℝ = 0 := by
  letI := J.fiberBundle; letI := J.vectorBundle
  intro hq v T S
  exact nativeAdjoint_derivation_skew (nativeAdjointChartConnection E J Aref Dref a q hq v)
    (nativeAdjointChartConnection_derivation E J Aref Dref a q hq v) T S

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
