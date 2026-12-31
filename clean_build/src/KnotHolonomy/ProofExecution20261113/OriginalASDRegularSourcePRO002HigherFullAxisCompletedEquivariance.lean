import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisPhysicalWeakJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 120000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisCompletedEquivariance
universe u

/-- Every completed original native full-axis zero read has the same induced
deck equivariance as its own original smooth cores. The proof uses their
original native closure and continuity of the literal L2 source pullback and
target action. It needs no full-support, preferred-frame measurability, right
parametrix, or identification of two different cover densities. -/
theorem same_original_completed_full_axis_read_retains_its_actual_tensor_deck_equivariance
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (p k : ℕ),
      let C := S.atlas.charts s
      let V := Model 4
      let U := ASDGeometry.uniformizingSource S.completion ν C.chart
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      let Jet := ASDDomains.JetSpace S.measure p k
      let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k
      let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k
      ∀ (W : Set V), MeasurableSet W → W ⊆ U →
      let flat := (volume : Measure V).restrict W
      ∀ (X : Submodule ℝ Jet),
        (X : Set Jet) = ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k →
      ∀ (coord : Fc ≃L[ℝ] A) (read : X →L[ℝ] Lp A 2 flat),
        (∀ (a : Core) (x : X), x.val = jet a →
          (fun z => read x z) =ᵐ[flat] fun z =>
            coord (originalOrbifoldTensorLift S.bundle C p a.val.val (a.property s) z)) →
      ∀ (j : ℤ) (D : V ≃ₗᵢ[ℝ] V)
        (rho : ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)
        (R : A ≃ₗᵢ[ℝ] A),
        (∀ z, D z = ASDAdjoint.deckCoordinates ν j z) →
        (∀ a, rho a = C.isotropy j a) →
        (∀ T : Fc, R (coord T) = coord
          (rho.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
            (T.compContinuousLinearMap (fun _ =>
              D.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
        MeasurePreserving (D.symm : V → V) flat flat →
        ∀ x : X, (fun z => R (read x (D.symm z))) =ᵐ[flat] fun z => read x z := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s p k C V U Fc A Jet Core jet W hW hWU flat X hX coord read hCore
    j D rho R hD hRho hAction hMP x
  let pull : Lp A 2 flat →L[ℝ] Lp A 2 flat :=
    (Lp.compMeasurePreservingₗᵢ ℝ (D.symm : V → V) hMP).toContinuousLinearMap
  let target := R.toContinuousLinearEquiv.toContinuousLinearMap
  let act : Lp A 2 flat →L[ℝ] Lp A 2 flat := (target.compLpL 2 flat).comp pull
  have hLiteral (f : Lp A 2 flat) :
      (fun z => act f z) =ᵐ[flat] fun z => R (f (D.symm z)) := by
    filter_upwards [target.coeFn_compLpL (pull f),Lp.coeFn_compMeasurePreserving f hMP]
      with z ht hp
    change target.compLpL 2 flat (pull f) z = _
    rw [ht]
    change R (Lp.compMeasurePreserving (D.symm : V → V) hMP f z) = _
    rw [hp]
    rfl
  have hCoreFixed (a : Core) (y : X) (hy : y.val = jet a) : act (read y) = read y := by
    let theta := originalOrbifoldTensorLift S.bundle C p a.val.val (a.property s)
    have hZero := hCore a y hy
    have hDeckFun : ASDAdjoint.deckCoordinates ν j =
        (D.toContinuousLinearEquiv.toContinuousLinearMap : V → V) :=
      funext (fun z => (hD z).symm)
    have hCovariant (z : V) (hz : D.symm z ∈ W) :
        theta z =
          rho.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
            ((theta (D.symm z)).compContinuousLinearMap (fun _ =>
              D.symm.toContinuousLinearEquiv.toContinuousLinearMap)) := by
      apply ContinuousMultilinearMap.ext
      intro v
      have hd := original_orbifold_tensor_lift_deck S.bundle C p a.val.val
        (a.property s) j (D.symm z) (hWU hz) (fun o => D.symm (v o))
      rw [hDeckFun,D.toContinuousLinearEquiv.toContinuousLinearMap.fderiv] at hd
      change theta (D (D.symm z)) (fun o => D (D.symm (v o))) =
        C.isotropy j (theta (D.symm z) (fun o => D.symm (v o))) at hd
      change theta z v = rho (theta (D.symm z) (fun o => D.symm (v o)))
      simpa only [D.apply_symm_apply,hRho] using hd
    apply Lp.ext
    filter_upwards [hLiteral (read y),hZero,hMP.quasiMeasurePreserving.ae hZero,
      hMP.quasiMeasurePreserving.ae (ae_restrict_mem hW)] with z ha hz hpre hWpre
    rw [ha,hpre,hz,hAction]
    exact congrArg coord (hCovariant z hWpre).symm
  have hx : x.val ∈ closure (Set.range jet) := by
    change x.val ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k
    rw [← hX]
    exact x.property
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp hx
  choose a ha using hz
  let xs (n : ℕ) : X := ⟨z n,by
    change z n ∈ (X : Set Jet)
    rw [hX]
    exact subset_closure ⟨a n,ha n⟩⟩
  have hxs : Tendsto xs atTop (𝓝 x) := tendsto_subtype_rng.mpr hlim
  have he (n : ℕ) : act (read (xs n)) = read (xs n) :=
    hCoreFixed (a n) (xs n) (ha n).symm
  have hFixed : act (read x) = read x :=
    tendsto_nhds_unique (((act.comp read).continuous.tendsto x).comp hxs)
      (((read.continuous.tendsto x).comp hxs).congr (fun n => (he n).symm))
  have hRead := hLiteral (read x)
  rw [hFixed] at hRead
  exact hRead.symm

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisCompletedEquivariance
