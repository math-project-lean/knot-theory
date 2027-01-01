import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01GlobalLocalInverseReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01NativeBoundaryEncode
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- The actual positive flow image contains a native neighborhood of every
original boundary point. The local preimage is explicitly decoded from the
constructed inverse chart: tangential start and normal time. -/
theorem actualGlobalFlow_image_mem_nhds (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n) (A : ℝ), 0 < A →
      ContinuousOn γ (actualBoundary x d n hn ×ˢ Set.Ico 0 A) →
      (∀ b ∈ actualBoundary x d n hn, γ (b,0) = b) →
      (∀ b ∈ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 A,
        HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I (fun s => γ (b,s))
          (Set.Ico 0 A) t (ContinuousLinearMap.toSpanSingleton ℝ
            (actualNormalizedInwardVector x d n hn (γ (b,t))))) →
      γ '' (actualBoundary x d n hn ×ˢ Set.Ico 0 A) ∈ nhds p := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let c := chartAt (EuclideanHalfSpace 4) p
  let q := I (c p)
  dsimp only
  intro γ A hA hc hi hd
  obtain ⟨W,hW,hpW,δ,hδ,hδA,v,K,hv,e,he,hqs,hqt,hsign,hmap,heS,heT,hread⟩ :=
    actualGlobalFlow_local_inverse_readback x d n hn p hp γ A hA hc hi hd
  have hps : p ∈ c.source := mem_chart_source (EuclideanHalfSpace 4) p
  have hqzero : q.ofLp 0 = 0 := actualBoundary_normal_zero_in_chart x d n hn p p hp hps
  have hPq : normalProjection4 q = 0 := by
    change q.ofLp 0 • normalUnit4 = 0
    rw [hqzero,zero_smul]
  have heq : e q = q := by
    rw [he]
    simp only [collarCoordinateFlow4,hPq,hqzero,sub_zero,ODE.globalSolution_zero]
  let u : CapFilledCarrier x d n → EuclideanSpace ℝ (Fin 4) := fun y => e.symm (extChartAt I p y)
  have hu0 : u p = q := by
    change e.symm q = q
    calc
      e.symm q = e.symm (e q) := congrArg e.symm heq.symm
      _ = q := e.left_inv hqs
  have hu : ContinuousAt u p := (e.symm.continuousAt hqt).comp (f := (extChartAt I p : CapFilledCarrier x d n → EuclideanSpace ℝ (Fin 4)))
    (hasMFDerivAt_extChartAt (I := I) hps).continuousAt
  let b0 : CapFilledCarrier x d n → EuclideanSpace ℝ (Fin 4) := fun y => u y - normalProjection4 (u y)
  have hb0 : ContinuousAt b0 p := hu.sub (normalProjection4.continuous.continuousAt.comp hu)
  have hb00 : b0 p = q := by simp only [b0,hu0,hPq,sub_zero]
  let β : CapFilledCarrier x d n → CapFilledCarrier x d n := fun y => (extChartAt I p).symm (b0 y)
  let τ : CapFilledCarrier x d n → ℝ := fun y => (u y).ofLp 0
  have hτ : ContinuousAt τ p := (EuclideanSpace.proj (0 : Fin 4)).continuous.continuousAt.comp hu
  have hτ0 : τ p = 0 := by change (u p).ofLp 0 = 0; rw [hu0,hqzero]
  have hbase : ContinuousAt (fun y => I.symm (b0 y)) p := I.continuous_symm.continuousAt.comp hb0
  have hbase0 : I.symm (b0 p) = c p := by rw [hb00]; exact I.left_inv (c p)
  have hbaseT : I.symm (b0 p) ∈ c.target := by rw [hbase0]; exact c.map_source hps
  have hcs : ContinuousAt c.symm (I.symm (b0 p)) := c.symm.continuousAt hbaseT
  have hβ : ContinuousAt β p := hcs.comp (f := fun y => I.symm (b0 y)) hbase
  have hβ0 : β p = p := by
    change c.symm (I.symm (b0 p)) = p
    rw [hbase0,c.left_inv hps]
  have hNsrc : ∀ᶠ y in nhds p, y ∈ c.source := c.open_source.mem_nhds hps
  have hNtgt : ∀ᶠ y in nhds p, extChartAt I p y ∈ e.target :=
    (hasMFDerivAt_extChartAt (I := I) hps).continuousAt.eventually (e.open_target.mem_nhds hqt)
  have hNb : ∀ᶠ y in nhds p, β y ∈ W := hβ.eventually (hW.mem_nhds (hβ0.symm ▸ hpW))
  have hNt : ∀ᶠ y in nhds p, τ y < δ := hτ.eventually (isOpen_Iio.mem_nhds (hτ0.symm ▸ hδ))
  have hNbase : ∀ᶠ y in nhds p, I.symm (b0 y) ∈ c.target :=
    hbase.eventually (c.open_target.mem_nhds hbaseT)
  filter_upwards [hNsrc,hNtgt,hNb,hNt,hNbase] with y hys hyt hyb hytδ hybase
  have huse : u y ∈ e.source := e.map_target hyt
  have hpos : 0 ≤ (extChartAt I p y).ofLp 0 := (c y).property
  have htimepos : 0 ≤ τ y := by
    have hh := (hsign (u y) huse).1
    have hey : e (u y) = extChartAt I p y := e.right_inv hyt
    rw [hey] at hh
    exact hh.mp hpos
  have hbzero : (b0 y).ofLp 0 = 0 := by
    change (u y).ofLp 0 - (normalProjection4 (u y)).ofLp 0 = 0
    rw [normalProjection4_zero_coordinate,sub_self]
  have hbtarget : b0 y ∈ (extChartAt I p).target := ⟨hbzero.ge,hybase⟩
  have hbB : β y ∈ actualBoundary x d n hn :=
    actualChart_normal_zero_boundary x d n hn p (b0 y) hbtarget hbzero
  have hclock : τ y ∈ Set.Ico 0 δ := ⟨htimepos,hytδ⟩
  have hpre : γ (β y,τ y) = y := by
    rw [hread (β y) ⟨hyb,hbB⟩ (τ y) hclock]
    have hchartβ : extChartAt I p (β y) = b0 y := (extChartAt I p).right_inv hbtarget
    rw [hchartβ]
    have hflow : ODE.globalSolution v hv (b0 y) (τ y) = extChartAt I p y := by
      calc
        ODE.globalSolution v hv (b0 y) (τ y) = collarCoordinateFlow4 v hv (u y) := rfl
        _ = e (u y) := (congrFun he (u y)).symm
        _ = extChartAt I p y := e.right_inv hyt
    rw [hflow]
    apply (extChartAt I p).left_inv
    simpa only [extChartAt,OpenPartialHomeomorph.extend_source] using hys
  exact ⟨(β y,τ y),⟨hbB,htimepos,lt_of_lt_of_le hytδ hδA⟩,hpre⟩

#print axioms actualGlobalFlow_image_mem_nhds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
