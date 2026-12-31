import KnotHolonomy.ProofExecution20261113.AdjointFirstTensorSmooth
import KnotHolonomy.ProofExecution20261113.AdjointConnectionLocalRegularity
import KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth

noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
namespace KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets
universe u
run_cmd do let err ← IO.getStderr; err.putStrLn "B34_BOUNDARY:BEGIN:NOT_PASS"; err.flush
private def smoothJetData :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T), ∀ k : ℕ,
      {S : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E)
        (CovariantSobolev.tensorRank p k) // CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel S} := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T hT k
  induction k with
  | zero => exact ⟨T, hT⟩
  | succ k prev =>
    exact ⟨fun q => AdjointFirstCovariantTensor.firstTensor E J g D.val prev.1 prev.2 q,
      AdjointFirstTensorSmooth.firstTensor_smooth E J g D.val prev.1 prev.2
        (AdjointConnectionLocalRegularity.nativeAdjointConnection_contMDiffOn E J A D)⟩

def smoothJetTensor :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T), ∀ k : ℕ, CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E)
      (CovariantSobolev.tensorRank p k) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T hT k
  exact (smoothJetData E J g A D T hT k).1

theorem smoothJetTensor_zero :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T), smoothJetTensor E J g A D T hT 0 = T := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T hT
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B34_BOUNDARY:smoothJetTensor_zero:NOT_PASS"; err.flush

theorem smoothJetTensor_smooth :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T), ∀ (k : ℕ), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (smoothJetTensor E J g A D T hT k) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T hT k
  exact (smoothJetData E J g A D T hT k).2

run_cmd do let err ← IO.getStderr; err.putStrLn "B34_BOUNDARY:smoothJetTensor_smooth:NOT_PASS"; err.flush

theorem smoothJetTensor_succ :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T), ∀ (k : ℕ), smoothJetTensor E J g A D T hT (k + 1) = fun q => AdjointFirstCovariantTensor.firstTensor E J g D.val (smoothJetTensor E J g A D T hT k) (smoothJetTensor_smooth E J g A D T hT k) q := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T hT k
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B34_BOUNDARY:smoothJetTensor_succ:NOT_PASS"; err.flush

theorem iteratedCovariantJet_eq_smoothJetTensor_on :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T), ∀ (k : ℕ) (U : Set (ASDGeometry.Complement G)), IsOpen U → ∀ (X : Fin (CovariantSobolev.tensorRank p k) → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)), (∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U) → ∀ (q : ASDGeometry.Complement G), q ∈ U → CovariantSobolev.iteratedCovariantJet ASDAdjoint.AdjointModel g D.val T k X q = smoothJetTensor E J g A D T hT k q (fun i => X i q) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T hT k U hU X hX q hq
  induction k generalizing U q with
  | zero => rfl
  | succ k ih =>
    change Fin (tensorRank p k + 1) → VectorField (n := 4) (M := ASDGeometry.Complement G) at X
    let Y : Fin (tensorRank p k) → VectorField (n := 4) (M := ASDGeometry.Complement G) := fun i => X i.succ
    let S := smoothJetTensor E J g A D T hT k
    have hY : ∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U := fun i => hX i.succ
    have heval := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J S
      (smoothJetTensor_smooth E J g A D T hT k) U hU Y hY
    have heq : ∀ x ∈ U, iteratedCovariantJet ASDAdjoint.AdjointModel g D.val T k Y x = S x (fun i => Y i x) := by
      intro x hx
      exact ih U hU Y hY x hx
    have hsection : ∀ᶠ x in 𝓝 q, iteratedCovariantJet ASDAdjoint.AdjointModel g D.val T k Y x = S x (fun i => Y i x) := by
      filter_upwards [hU.mem_nhds hq] with x hx
      exact heq x hx
    have htotal : (fun x => (⟨x, iteratedCovariantJet ASDAdjoint.AdjointModel g D.val T k Y x⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) =ᶠ[𝓝 q]
        (fun x => (⟨x, S x (fun i => Y i x)⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) := by
      filter_upwards [hsection] with x hx
      rw [hx]
    have hnew := (heval q hq).contMDiffAt (hU.mem_nhds hq)
    have hold := hnew.congr_of_eventuallyEq htotal
    have hcov := D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hold.mdifferentiableAt (by simp)) (hnew.mdifferentiableAt (by simp))
      (Filter.univ_mem : (Set.univ : Set (ASDGeometry.Complement G)) ∈ 𝓝 q) hsection
    have hupdate (i : Fin (tensorRank p k)) :
        ∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
          (fun x => (⟨x, Function.update Y i (leviCivitaFormula g (Y i) (X 0)) j x⟩ :
            TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U := by
      intro j
      by_cases h : j = i
      · subst j
        simpa using leviCivitaFormula_contMDiffOn g U hU (X 0) (Y i) (hX (show Fin (tensorRank p k + 1) from 0)) (hY i)
      · simpa [Function.update, h] using hY j
    have hcorr (i : Fin (tensorRank p k)) :
        iteratedCovariantJet ASDAdjoint.AdjointModel g D.val T k (Function.update Y i (leviCivitaFormula g (Y i) (X 0))) q =
          S q (fun j => Function.update Y i (leviCivitaFormula g (Y i) (X 0)) j q) :=
      ih U hU _ (hupdate i) q hq
    have hstep : covariantStep ASDAdjoint.AdjointModel g D.val (tensorRank p k) (iteratedCovariantJet ASDAdjoint.AdjointModel g D.val T k) X q =
        covariantStep ASDAdjoint.AdjointModel g D.val (tensorRank p k) (fun Z x => S x (fun i => Z i x)) X q := by
      simp only [covariantStep]
      change D.val (iteratedCovariantJet ASDAdjoint.AdjointModel g D.val T k Y) q (X 0 q) - _ =
        D.val (fun x => S x (fun i => Y i x)) q (X 0 q) - _
      rw [hcov]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact hcorr i
    change covariantStep ASDAdjoint.AdjointModel g D.val (tensorRank p k) (iteratedCovariantJet ASDAdjoint.AdjointModel g D.val T k) X q = _
    rw [hstep, smoothJetTensor_succ]
    exact AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D.val S
      (smoothJetTensor_smooth E J g A D T hT k) q X
      (fun i => ((hX i q hq).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp))

run_cmd do let err ← IO.getStderr; err.putStrLn "B34_BOUNDARY:iteratedCovariantJet_eq_smoothJetTensor_on:NOT_PASS"; err.flush

theorem smoothJetTensor_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T), ∀ (k : ℕ) (q : ASDGeometry.Complement G), ⇑(smoothJetTensor E J g A D T hT k q) = fun v => CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T k q v := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T hT k q
  funext v
  have hex (i : Fin (tensorRank p k)) :=
    FiberBundle.exists_contMDiffOn_extend (I := 𝓡 4) (k := ∞) (Model 4) (v i)
  choose s hs hsmooth using hex
  have hsall : (⋂ i, s i) ∈ 𝓝 q := Filter.iInter_mem.mpr hs
  obtain ⟨U, hUsub, hU, hq⟩ := mem_nhds_iff.mp hsall
  have hX : ∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, FiberBundle.extend (Model 4) (v i) x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U := by
    intro i
    exact (hsmooth i).mono (fun x hx => (Set.mem_iInter.mp (hUsub hx)) i)
  have h := iteratedCovariantJet_eq_smoothJetTensor_on E J g A D T hT k U hU
    (fun i => FiberBundle.extend (Model 4) (v i)) hX q hq
  simpa [jetAt, FiberBundle.extend_apply_self] using h.symm

run_cmd do let err ← IO.getStderr; err.putStrLn "B34_BOUNDARY:smoothJetTensor_full_value:NOT_PASS"; err.flush

run_cmd do let err ← IO.getStderr; err.putStrLn "B34_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets
