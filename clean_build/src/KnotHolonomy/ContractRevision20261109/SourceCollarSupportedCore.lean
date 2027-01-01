import KnotHolonomy.ContractRevision20261109.SourceCollarCoreAlgebra
import Mathlib.Topology.Sequences

/-! Supported smooth cores and their literal finite-jet closure.  The
support is a zero germ outside the specified collar; no new Sobolev norm
or unrelated carrier is substituted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261109.SourceCollarSupportedCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021 CovariantSobolev
open SourceCollarCoreNorm SourceCollarCoreAlgebra

variable {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [SecondCountableTopology M] [T2Space M] [MeasurableSpace M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  (g : SmoothMetric (n := 4) M) (A : CovariantDerivative (𝓡 4) F V)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (mu : Measure M) (p k : ℕ)

def actualCoreZero : SmoothFiniteNormCore F g A b mu (fun _ => 1) p k :=
  ⟨0,smoothTensor_zero F p,fun j => by
    rw [NativeJetLinearity.weightedJet_zero]
    exact MemLp.zero⟩

def actualCoreAdd (P T : SmoothFiniteNormCore F g A b mu (fun _ => 1) p k) :
    SmoothFiniteNormCore F g A b mu (fun _ => 1) p k :=
  ⟨(fun x => P.val x+T.val x),smoothTensor_add F P.val T.val P.property.1 T.property.1,
    fun j => by
      rw [NativeJetLinearity.weightedJet_add_of_smoothTensor F g A b (fun _ => 1)
        hA P.val T.val P.property.1 T.property.1]
      exact (P.property.2 j).add (T.property.2 j)⟩

def actualCoreSmul (a : ℝ) (P : SmoothFiniteNormCore F g A b mu (fun _ => 1) p k) :
    SmoothFiniteNormCore F g A b mu (fun _ => 1) p k :=
  ⟨(fun x => a • P.val x),smoothTensor_smul F P.val P.property.1 (fun _ => a) contMDiff_const,
    fun j => by
      rw [NativeJetLinearity.weightedJet_const_smul_of_smoothTensor F g A b (fun _ => 1)
        hA P.val P.property.1 a]
      exact (P.property.2 j).const_smul a⟩

theorem actualCoreZero_jetLp :
    jetLpMap F g A b mu (fun _ => 1) p k (actualCoreZero F g A b mu p k) = 0 := by
  apply PiLp.ext
  intro j
  simp [jetLpMap,actualCoreZero,NativeJetLinearity.weightedJet_zero]

theorem actualCoreAdd_jetLp
    (P T : SmoothFiniteNormCore F g A b mu (fun _ => 1) p k) :
    jetLpMap F g A b mu (fun _ => 1) p k (actualCoreAdd F g A b hA mu p k P T) =
      jetLpMap F g A b mu (fun _ => 1) p k P +
        jetLpMap F g A b mu (fun _ => 1) p k T := by
  apply PiLp.ext
  intro j
  change ((actualCoreAdd F g A b hA mu p k P T).property.2 j).toLp _ =
    (P.property.2 j).toLp _ + (T.property.2 j).toLp _
  apply MemLp.toLp_congr _ ((P.property.2 j).add (T.property.2 j))
  exact Eventually.of_forall (congrFun
    (NativeJetLinearity.weightedJet_add_of_smoothTensor F g A b (fun _ => 1)
      hA P.val T.val P.property.1 T.property.1 j.val))

theorem actualCoreSmul_jetLp (a : ℝ)
    (P : SmoothFiniteNormCore F g A b mu (fun _ => 1) p k) :
    jetLpMap F g A b mu (fun _ => 1) p k (actualCoreSmul F g A b hA mu p k a P) =
      a • jetLpMap F g A b mu (fun _ => 1) p k P := by
  apply PiLp.ext
  intro j
  change ((actualCoreSmul F g A b hA mu p k a P).property.2 j).toLp _ =
    a • (P.property.2 j).toLp _
  apply MemLp.toLp_congr _ ((P.property.2 j).const_smul a)
  exact Eventually.of_forall (congrFun
    (NativeJetLinearity.weightedJet_const_smul_of_smoothTensor F g A b (fun _ => 1)
      hA P.val P.property.1 a j.val))

variable (Q : Set M)

theorem zero_germs : ZeroOutsideGerms (actualCoreZero F g A b mu p k).val Q := by
  intro x hx
  exact ⟨univ,isOpen_univ,mem_univ x,fun _ _ => rfl⟩

theorem add_germs
    (P T : SmoothFiniteNormCore F g A b mu (fun _ => 1) p k)
    (hP : ZeroOutsideGerms P.val Q) (hT : ZeroOutsideGerms T.val Q) :
    ZeroOutsideGerms (actualCoreAdd F g A b hA mu p k P T).val Q := by
  intro x hx
  obtain ⟨O,hO,hxO,hPO⟩ := hP x hx
  obtain ⟨O',hO',hxO',hTO⟩ := hT x hx
  refine ⟨O ∩ O',hO.inter hO',⟨hxO,hxO'⟩,?_⟩
  intro y hy
  change P.val y+T.val y=0
  rw [hPO y hy.1,hTO y hy.2,add_zero]

theorem smul_germs (a : ℝ)
    (P : SmoothFiniteNormCore F g A b mu (fun _ => 1) p k)
    (hP : ZeroOutsideGerms P.val Q) :
    ZeroOutsideGerms (actualCoreSmul F g A b hA mu p k a P).val Q := by
  intro x hx
  obtain ⟨O,hO,hxO,hPO⟩ := hP x hx
  refine ⟨O,hO,hxO,?_⟩
  intro y hy
  change a • P.val y=0
  rw [hPO y hy,smul_zero]

/-- The range consists of actual supported smooth tensors and their same
finite jets. Its submodule laws are witnessed by genuine tensor algebra. -/
def supportedCoreRange : Submodule ℝ (JetL2 (n := 4) (r := r) mu p k) where
  carrier := {v | ∃ P : SmoothFiniteNormCore F g A b mu (fun _ => 1) p k,
    ZeroOutsideGerms P.val Q ∧ jetLpMap F g A b mu (fun _ => 1) p k P = v}
  zero_mem' := ⟨actualCoreZero F g A b mu p k,zero_germs F g A b mu p k Q,
    actualCoreZero_jetLp F g A b mu p k⟩
  add_mem' := by
    rintro _ _ ⟨P,hP,rfl⟩ ⟨T,hT,rfl⟩
    exact ⟨actualCoreAdd F g A b hA mu p k P T,add_germs F g A b hA mu p k Q P T hP hT,
      actualCoreAdd_jetLp F g A b hA mu p k P T⟩
  smul_mem' := by
    rintro a _ ⟨P,hP,rfl⟩
    exact ⟨actualCoreSmul F g A b hA mu p k a P,smul_germs F g A b hA mu p k Q a P hP,
      actualCoreSmul_jetLp F g A b hA mu p k a P⟩

def supportedJetSubmodule : Submodule ℝ (JetL2 (n := 4) (r := r) mu p k) :=
  (supportedCoreRange F g A b hA mu p k Q).topologicalClosure

abbrev SupportedJetModule := ↥(supportedJetSubmodule F g A b hA mu p k Q)

theorem supportedJetSubmodule_isClosed :
    IsClosed (supportedJetSubmodule F g A b hA mu p k Q :
      Set (JetL2 (n := 4) (r := r) mu p k)) := isClosed_closure

/-- One actual supported tensor sequence approximates all finite jets
simultaneously, solely from the specified closure definition. -/
theorem supported_core_sequence (u : SupportedJetModule F g A b hA mu p k Q) :
    ∃ P : ℕ → SmoothFiniteNormCore F g A b mu (fun _ => 1) p k,
      (∀ i,ZeroOutsideGerms (P i).val Q) ∧
      Tendsto (fun i => jetLpMap F g A b mu (fun _ => 1) p k (P i)) atTop (𝓝 u.val) := by
  classical
  have hu : u.val ∈ closure (supportedCoreRange F g A b hA mu p k Q :
      Set (JetL2 (n := 4) (r := r) mu p k)) := u.property
  obtain ⟨v,hv,hconv⟩ := mem_closure_iff_seq_limit.mp hu
  change ∀ i,∃ P : SmoothFiniteNormCore F g A b mu (fun _ => 1) p k,
    ZeroOutsideGerms P.val Q ∧ jetLpMap F g A b mu (fun _ => 1) p k P=v i at hv
  choose P hP using hv
  refine ⟨P,fun i => (hP i).1,?_⟩
  have heq : (fun i => jetLpMap F g A b mu (fun _ => 1) p k (P i)) = v :=
    funext (fun i => (hP i).2)
  rw [heq]
  exact hconv

end KnotHolonomy.ContractRevision20261109.SourceCollarSupportedCore
