import KnotHolonomy.ProofExecution20261113.OriginalASDSameLowScalarInverseGivesItsExactTransportedReferenceForcing
import KnotHolonomy.ProofExecution20261113.OriginalASDSameInverseRightHandSideHasItsActualHigherWeakJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameTransportedReferenceForcingHasTheCombinedWeakJets

open private same_weak_right_hand_side from KnotHolonomy.ProofExecution20261113.OriginalASDSameInverseRightHandSideHasItsActualHigherWeakJets

universe u

set_option linter.style.haveILetI false in
theorem the_exact_transported_reference_forcing_has_the_same_subtracted_weak_arrays :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Aref := S.reference.val.val;
  let Jet := fun k : ℕ => ASDDomains.JetSpace μ 0 k;
  let Native := fun k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let h := S.order - 1;
  ∀ (X : (k : ℕ) → Submodule ℝ (Jet k)),
    (∀ k, (X k : Set (Jet k)) = Native k) →
    ∀ (loY : X h →L[ℝ] X 0) (L₀ Nref : X 2 →L[ℝ] X 0)
      (gR gRef : ℝ →L[ℝ] X 0) (Rlow : WithLp 2 (X 2 × ℝ) ≃L[ℝ] X 0),
      (∀ d : WithLp 2 (X 2 × ℝ), Rlow d = L₀ (WithLp.ofLp d).1 + gR (WithLp.ofLp d).2) →
      ∀ (s : Completion.Surface disk),
        let C := S.atlas.charts s;
        let V := Model 4;
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let inc : Off → V := Subtype.val;
        let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
        let lith := (stdOrthonormalBasis ℝ ad).repr;
        ∀ W : Set V, IsOpen W →
          let vol := (volume : Measure V);
          let phys := (vol.restrict W).withDensity (fun z => ENNReal.ofReal (ρ z));
          let mZ := ((vol.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' W);
          ∀ (G₀ : Lp Z 2 μ →L[ℝ] Lp ad 2 phys) (y : X h),
            let low := loY y;
            let state := WithLp.ofLp (Rlow.symm low);
            let x := state.1;
            let c := state.2;
            let read := fun (b : X 0) => G₀ (b.val.ofLp 0);
            ∀ Wsmall : Set V, IsOpen Wsmall → Wsmall ⊆ W →
              let flat := vol.restrict Wsmall;
              let smallOff := ((vol.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' Wsmall);
              let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
              let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
              let Weak := fun (m : ℕ) (jets : List (Fin 4) → Lp F 2 flat) =>
                ∀ (word : List (Fin 4)) (i : Fin 4), word.length < m →
                  ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Wsmall →
                    (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂flat) =
                      -(∫ z : V, inner ℝ (jets word z) (fderiv ℝ v z (d i)) ∂flat);
              ∀ (m : ℕ) (target cartRef cartDiff pert : List (Fin 4) → Lp F 2 flat),
                Weak m target → Weak m cartRef → Weak m cartDiff → Weak m pert →
                ((fun z : Off => target [] z.val) =ᵐ[smallOff] fun z => lith (read low z.val)) →
                ((fun z : Off => cartRef [] z.val) =ᵐ[smallOff] fun z => lith (read (gRef c) z.val)) →
                ((fun z : Off => cartDiff [] z.val) =ᵐ[smallOff] fun z => lith (read ((gR-gRef) c) z.val)) →
                ((fun z : Off => pert [] z.val) =ᵐ[smallOff] fun z => lith (read ((L₀-Nref) x) z.val)) →
                let out := fun word => target word - cartRef word - cartDiff word - pert word;
                Weak m out ∧
                ((fun z : Off => out [] z.val) =ᵐ[smallOff] fun z => lith (read (Nref x) z.val)) ∧
                ∀ word, ‖out word‖ ≤ ‖target word‖ + ‖cartRef word‖ + ‖cartDiff word‖ + ‖pert word‖
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩







  intro E J g Dref μ ad endMap Aref Jet Native Z h X hX loY L₀ Nref gR gRef Rlow hSplit
    s C V Off inc ρ lith W hW vol phys mZ G₀ y low state x c read
    Wsmall hSmall hSub flat smallOff F d Weak m target cartRef cartDiff pert
    hTarget hRef hDiff hPert hTargetRead hRefRead hDiffRead hPertRead out
  obtain ⟨_,_,hExact⟩ :=
    OriginalASDSameLowScalarInverseGivesItsExactTransportedReferenceForcing.the_same_low_inverse_state_has_the_reference_forcing_in_the_actual_transported_read
      S X hX loY L₀ Nref gR gRef Rlow hSplit s W hW G₀ y
  have hSubset : smallOff ≤ mZ := Measure.restrict_mono (Set.preimage_mono hSub) le_rfl
  have hOff : IsOpen Off := C.offAxis_open
  have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff.measurableSet
  have hQ : Measure.QuasiMeasurePreserving inc smallOff flat := by
    have hEq : smallOff = (flat.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val)) := by
      dsimp only [smallOff,flat]
      rw [restrict_withDensity (hSmall.measurableSet.preimage hInc.measurable),hInc.comap_restrict]
    have hAC : smallOff ≪ flat.comap inc := by
      rw [hEq]
      exact withDensity_absolutelyContinuous _ _
    have hBase : Measure.QuasiMeasurePreserving inc (flat.comap inc) flat := by
      refine ⟨hInc.measurable,?_⟩
      rw [map_comap_subtype_coe hOff.measurableSet]
      exact Measure.restrict_le_self.absolutelyContinuous
    exact hBase.mono_left hAC
  refine ⟨?_,?_,?_⟩
  · have hWeak :=
      same_weak_right_hand_side (1 : ℝ) target cartRef cartDiff pert
        (fun word i hi v hv => hTarget word i hi v hv.1 hv.2.1 hv.2.2)
        (fun word i hi v hv => hRef word i hi v hv.1 hv.2.1 hv.2.2)
        (fun word i hi v hv => hDiff word i hi v hv.1 hv.2.1 hv.2.2)
        (fun word i hi v hv => hPert word i hi v hv.1 hv.2.1 hv.2.2)
    intro word i hi v hv hc hs
    have hJets : (fun word => target word - (1 : ℝ) • (cartRef word + cartDiff word) - pert word) = out := by
      funext word
      change _ = target word - cartRef word - cartDiff word - pert word
      simp only [one_smul,sub_sub]
    rw [hJets] at hWeak
    exact hWeak word i hi v ⟨hv,hc,hs⟩
  · let a := target []
    let b := cartRef []
    let j := cartDiff []
    let e := pert []
    filter_upwards [hQ.ae_eq_comp (Lp.coeFn_sub a b),hQ.ae_eq_comp (Lp.coeFn_sub (a-b) j),
      hQ.ae_eq_comp (Lp.coeFn_sub (a-b-j) e),hTargetRead,hRefRead,hDiffRead,hPertRead,
      hExact.filter_mono (ae_mono hSubset)] with z hab habj habje ha hb hj he hFinal
    change (a-b) z.val = a z.val - b z.val at hab
    change (a-b-j) z.val = (a-b) z.val - j z.val at habj
    change (a-b-j-e) z.val = (a-b-j) z.val - e z.val at habje
    change a z.val = _ at ha
    change b z.val = _ at hb
    change j z.val = _ at hj
    change e z.val = _ at he
    change (a-b-j-e) z.val = _
    rw [habje,habj,hab,ha,hb,hj,he]
    exact hFinal.symm
  · intro word
    calc
      ‖out word‖ ≤ ‖target word - cartRef word - cartDiff word‖ + ‖pert word‖ :=
        norm_sub_le _ _
      _ ≤ (‖target word - cartRef word‖ + ‖cartDiff word‖) + ‖pert word‖ :=
        add_le_add (norm_sub_le _ _) (le_refl ‖pert word‖)
      _ ≤ _ := add_le_add
        (add_le_add (norm_sub_le _ _) (le_refl ‖cartDiff word‖)) (le_refl ‖pert word‖)

end KnotHolonomy.ProofExecution20261113.OriginalASDSameTransportedReferenceForcingHasTheCombinedWeakJets
