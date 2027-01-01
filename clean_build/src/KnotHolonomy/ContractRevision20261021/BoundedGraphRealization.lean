import KnotHolonomy.ContractRevision20261020.NativeGraphBoundedRealization
import KnotHolonomy.ContractRevision20261021.GraphSubmodules
import KnotHolonomy.ContractRevision20261021.GraphCarriers

set_option maxHeartbeats 8000000

/-! E21 proof reduction only: the displayed actual core-output and norm-bound
premises remain theorem obligations, never new fields of FullContract.Input.
Fredholmness and the index formula are not supplied by this reduction.

 The quantitative graph argument is applied to the literal E21
source, target, core graph and closure. Only actual core output existence
and its uniform norm estimate remain in this analytic reduction; no
full-domain projection, replacement operator or Fredholm claim is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261021.BoundedGraphRealization
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeGraphBoundedRealization
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
open KnotHolonomy.ContractRevision20261021.GraphCarriers
open KnotHolonomy.ContractRevision20261021.GraphSubmodules
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)
  (g : ASDGeometry.Metric G) (mu : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (m : ℕ) (phi : ASDGeometry.Complement G → ℝ)

theorem revisedNativeRealizes_of_actual_core_outputs_and_bound
    (hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi)
    (a : ASDAdjoint.CovariantTensor E 1)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ v ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.CoreGraph E J atlas g mu Aref Dref m phi a,
      ‖v.2‖ ≤ B*‖v.1‖)
    (houtputs : ∀ b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore E J atlas g mu Aref Dref m,
      ∃ y : KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m,
        (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g mu Aref.val.val Dref 1 m b,y) ∈
          KnotHolonomy.ContractRevision20261021.ASDLinearization.CoreGraph E J atlas g mu Aref Dref m phi a) :
    ∃ L : revisedSourceSubmodule E J atlas g mu Aref Dref m →L[ℝ]
        revisedTargetSubmodule E J atlas g mu Aref Dref m,
      KnotHolonomy.ContractRevision20261021.ASDLinearization.Realizes E J atlas g mu Aref Dref m phi a
        (revisedSourceSubmodule E J atlas g mu Aref Dref m)
        (revisedTargetSubmodule E J atlas g mu Aref Dref m) L ∧
      ∀ x, ‖L x‖ ≤ B*‖x‖ := by
  let P := revisedSourceSubmodule E J atlas g mu Aref Dref m
  let Q := revisedTargetSubmodule E J atlas g mu Aref Dref m
  have hP : IsClosed (P : Set (KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m)) :=
    revisedSourceSubmodule_isClosed E J atlas g mu Aref Dref m
  have hQ : IsClosed (Q : Set (KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m)) :=
    revisedTargetSubmodule_isClosed E J atlas g mu Aref Dref m
  letI : CompleteSpace P := hP.completeSpace_coe
  letI : CompleteSpace Q := hQ.completeSpace_coe
  let embed : (P × Q) →L[ℝ]
      (KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m × KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m) :=
    P.subtypeL.prodMap Q.subtypeL
  let H := (revisedNativeClosedGraphSubmodule E J atlas g mu Aref Dref m phi hphi a).comap
    embed.toLinearMap
  have hH : IsClosed (H : Set (P × Q)) :=
    (revisedNativeClosedGraphSubmodule_isClosed E J atlas g mu Aref Dref m phi hphi a).preimage
      embed.continuous
  have hclosure : ∀ v ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.ClosedGraph E J atlas g mu Aref Dref m phi a,
      ‖v.2‖ ≤ B*‖v.1‖ := by
    apply closure_minimal hbound
    exact isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst.norm)
  have hHbound (v : H) : ‖v.val.2‖ ≤ B*‖v.val.1‖ :=
    hclosure (embed v.val) v.property
  have hdense : DenseRange (fun v : H => v.val.1) := by
    intro x
    have hx := x.property
    change x.val ∈ closure (range (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g mu Aref.val.val Dref 1 m)) at hx
    obtain ⟨s,hs,hconv⟩ := mem_closure_iff_seq_limit.mp hx
    choose b hb using hs
    let seq : ℕ → P := fun n => ⟨KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g mu Aref.val.val Dref 1 m (b n),
      subset_closure ⟨b n,rfl⟩⟩
    apply mem_closure_iff_seq_limit.mpr
    refine ⟨seq,?_,?_⟩
    · intro n
      obtain ⟨y,hy⟩ := houtputs (b n)
      have hyQ : y ∈ Q :=
        (revisedNativeCoreGraph_subset_source_target E J atlas g mu Aref Dref m phi a hy).2
      refine ⟨⟨(seq n,⟨y,hyQ⟩),?_⟩,rfl⟩
      exact subset_closure hy
    · apply tendsto_subtype_rng.mpr
      have heq : (fun n => (seq n).val) = s := funext hb
      rw [heq]
      exact hconv
  obtain ⟨L,hgraph,hLbound⟩ := nativeClosedGraph_bounded_realization H hH B hB hHbound hdense
  refine ⟨L,⟨rfl,rfl,hP,hQ,?_⟩,hLbound⟩
  apply Set.ext
  intro v
  constructor
  · rintro ⟨x,rfl⟩
    have hx : (x,L x) ∈ H := by
      change (x,L x) ∈ (H : Set (P × Q))
      rw [← hgraph]
      exact ⟨x,rfl⟩
    exact hx
  · intro hv
    let x : P := ⟨v.1,revisedNativeClosedGraph_fst_mem E J atlas g mu Aref Dref m phi a hv⟩
    let y : Q := ⟨v.2,revisedNativeClosedGraph_snd_mem E J atlas g mu Aref Dref m phi a hv⟩
    have hxy : (x,y) ∈ H := hv
    change (x,y) ∈ (H : Set (P × Q)) at hxy
    rw [← hgraph] at hxy
    obtain ⟨z,hz⟩ := hxy
    refine ⟨z,?_⟩
    exact congrArg (fun w : P × Q =>
      ((w.1 : KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m),(w.2 : KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m))) hz


#print axioms revisedNativeRealizes_of_actual_core_outputs_and_bound

end KnotHolonomy.ContractRevision20261021.BoundedGraphRealization
