import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeAdjointProductRule
import KnotHolonomy.ContractRevision20261020.NativeLocalConnectionRegularity

/-!
The original induced commutator Leibniz law on genuine open local sections.
A smooth bump supplies global test sections with the SAME germs; native
locality then removes the bump. There is no unsupported passage from
ContMDiffAt infinity to one common smooth neighborhood.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeUniformCommutatorBound NativeWeakCurvatureConstruction

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- A genuine common open smoothness domain admits a global smooth section
with the same germ at each specified point. -/
theorem nativeLocalSection_smoothExtension
    (s : (x : M) → V x) (U : Set M) (hU : IsOpen U)
    (hs : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,F)) ∞
      (fun x => (⟨x,s x⟩ : TotalSpace F V)) U)
    (q : M) (hq : q ∈ U) :
    ∃ t : (x : M) → V x,
      ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,F)) ∞
        (fun x => (⟨x,t x⟩ : TotalSpace F V)) ∧ (∀ᶠ x in 𝓝 q, t x = s x) := by
  obtain ⟨psi,_,hpsi⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) q).mem_iff.mp (hU.mem_nhds hq)
  refine ⟨(psi : M → ℝ) • s, ?_, ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport psi.contMDiff.contMDiffOn hU hpsi hs
  · filter_upwards [psi.eventuallyEq_one] with x hx
    simp only [Pi.smul_apply', hx, Pi.one_apply, one_smul]

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open ASDSectors ASDAdjoint
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

/-- Local smoothness of the actual fiber commutator through the prescribed
unitary frame conjugation, at the exact same physical point. -/
theorem originalAdjointCommutator_section_contMDiffAt
    (T S : Section E) (q : ASDGeometry.Complement G)
    (hT : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
        (fun x => (⟨x,T x⟩ : TotalSpace AdjointModel (Fiber E))) q)
    (hS : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
        (fun x => (⟨x,S x⟩ : TotalSpace AdjointModel (Fiber E))) q) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
      (fun x => (⟨x,actualCommutator (E.Fiber x) (T x) (S x)⟩ :
        TotalSpace AdjointModel (Fiber E))) q := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let e := trivializationAt AdjointModel (Fiber E) q
  have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt AdjointModel (Fiber E) q
  rw [e.contMDiffAt_section_iff hq]
  have hTc := (e.contMDiffAt_section_iff hq).mp hT
  have hSc := (e.contMDiffAt_section_iff hq).mp hS
  have hbilinear : ContMDiffAt (𝓡 4) 𝓘(ℝ,AdjointModel) ∞
      (fun x => commutatorContinuous SU2Model (e ⟨x,T x⟩).2 (e ⟨x,S x⟩).2) q :=
    ((commutatorContinuous SU2Model).contMDiffAt.comp q hTc).clm_apply hSc
  apply hbilinear.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  exact chart_actualCommutator E J q x hx (T x) (S x)

variable (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- Genuine local-section Leibniz rule for the SAME original induced
connection; all global test-section hypotheses are derived using a bump. -/
theorem nativeAdjointCommutator_leibniz_on
    (U : Set (ASDGeometry.Complement G)) (hU : IsOpen U)
    (T S : Section E)
    (hT : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
        (fun x => (⟨x,T x⟩ : TotalSpace AdjointModel (Fiber E))) U)
    (hS : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
        (fun x => (⟨x,S x⟩ : TotalSpace AdjointModel (Fiber E))) U)
    (q : ASDGeometry.Complement G) (hq : q ∈ U) (v : TangentSpace (𝓡 4) q) :
    Dref.val (fun x => actualCommutator (E.Fiber x) (T x) (S x)) q v =
      actualCommutator (E.Fiber q) (Dref.val T q v) (S q) +
        actualCommutator (E.Fiber q) (T q) (Dref.val S q v) := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  obtain ⟨T',hT',heT⟩ := nativeLocalSection_smoothExtension AdjointModel T U hU hT q hq
  obtain ⟨S',hS',heS⟩ := nativeLocalSection_smoothExtension AdjointModel S U hU hS q hq
  have hTat := (hT q hq).contMDiffAt (hU.mem_nhds hq)
  have hSat := (hS q hq).contMDiffAt (hU.mem_nhds hq)
  have hDT := Dref.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hT' q).mdifferentiableAt (by simp)) (hTat.mdifferentiableAt (by simp)) (by simp) heT
  have hDS := Dref.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hS' q).mdifferentiableAt (by simp)) (hSat.mdifferentiableAt (by simp)) (by simp) heS
  have hbr' := originalAdjointCommutator_section_smooth E J T' S' hT' hS'
  have hbr := originalAdjointCommutator_section_contMDiffAt E J T S q hTat hSat
  have hebr : ∀ᶠ x in 𝓝 q, actualCommutator (E.Fiber x) (T' x) (S' x) =
      actualCommutator (E.Fiber x) (T x) (S x) := by
    filter_upwards [heT,heS] with x ht hs
    rw [ht,hs]
  have hDB := Dref.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hbr' q).mdifferentiableAt (by simp)) (hbr.mdifferentiableAt (by simp)) (by simp) hebr
  have h := nativeAdjointCommutator_leibniz E J Aref Dref T' S' hT' hS' q v
  rw [hDB,hDT,hDS,heT.self_of_nhds,heS.self_of_nhds] at h
  exact h

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
