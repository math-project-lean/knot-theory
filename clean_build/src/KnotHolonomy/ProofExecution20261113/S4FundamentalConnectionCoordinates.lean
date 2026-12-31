import KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

noncomputable section
open Set Function Filter Bundle Manifold Module
open scoped BigOperators Topology ContDiff Manifold Bundle Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
namespace KnotHolonomy.ProofExecution20261113.S4FundamentalConnectionCoordinates
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.ASDSectors
universe u
abbrev S4 := S4StereographicMetric.S4
run_cmd do let err ← IO.getStderr; err.putStrLn "B158:BEGIN:NOT_PASS"; err.flush

def fundamentalGamma (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (a p : S4) (v : TangentSpace (𝓡 4) p) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p
    (A (fun q : S4 => (S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ q
      ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) p v)) i

theorem fundamental_gamma_data_values :
  fundamentalGamma = (fun (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (a p : S4) (v : TangentSpace (𝓡 4) p) (i j : Fin 2) =>
    ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p
      (A (fun q : S4 => (S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ q
        ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) p v)) i) := by rfl
run_cmd do let err ← IO.getStderr; err.putStrLn "B158:DATA_DRAFT:NOT_PASS"; err.flush

theorem fundamental_connection_local_smooth
    (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    ∀ (D : CovariantDerivative (𝓡 4) SU2Model (E.Fiber)),
      CovariantDerivative.ContMDiffCovariantDerivative D ∞ →
      ∀ (U : Set (S4)), IsOpen U →
        ContMDiffCovariantDerivativeOn (F := SU2Model) ∞ D.toFun U := by
  intro D hD U hU
  refine ⟨?_⟩
  intro σ hσ
  intro q hq
  obtain ⟨χ, -, hχU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp (hU.mem_nhds hq)
  let τ : ∀ x : S4, E.Fiber x := fun x => χ x • σ x
  have hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model (E.Fiber))) := by
    change ∀ x, ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model (E.Fiber))) x
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hs := (hσ x (hχU hx)).contMDiffAt (hU.mem_nhds (hχU hx))
      simpa [τ] using χ.contMDiffAt.smul_section hs
    · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have : y ∉ support χ := fun hy' => hy (subset_closure hy')
        simpa [Function.mem_support] using this
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := SU2Model)
        (E := E.Fiber) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp [τ, hy, Bundle.zeroSection]
  have hτon : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) (∞ + 1)
      (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model (E.Fiber))) Set.univ := by
    simpa using hτ.contMDiffOn
  have hDτ := hD.contMDiff.contMDiff hτon
  have hDτq := (hDτ q (Set.mem_univ q)).contMDiffAt (Filter.univ_mem)
  obtain ⟨V, hVsub, hVo, hqV⟩ := mem_nhds_iff.mp χ.eventuallyEq_one
  have hVe : ∀ y ∈ V, χ y = 1 := by
    intro y hy
    exact hVsub hy
  have hVU : V ⊆ U := by
    intro y hy
    apply hχU
    apply subset_closure
    simp [Function.mem_support, hVe y hy]
  have heq : ∀ᶠ y in 𝓝 q, D σ y = D τ y := by
    filter_upwards [hVo.mem_nhds hqV] with y hy
    apply D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (((hσ y (hVU hy)).contMDiffAt (hU.mem_nhds (hVU hy))).mdifferentiableAt (by simp))
      (hτ.contMDiffAt.mdifferentiableAt (by simp)) Filter.univ_mem
    filter_upwards [hVo.mem_nhds hy] with z hz
    simp [τ, hVe z hz]
  apply ContMDiffAt.contMDiffWithinAt
  apply hDτq.congr_of_eventuallyEq
  filter_upwards [heq] with y hy
  simp only [hy]

run_cmd do let err ← IO.getStderr; err.putStrLn "B158:ORIGINAL_LOCALITY_DRAFT:NOT_PASS"; err.flush
private theorem globalize_original_section
    (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    ∀ (U : Set (S4)), IsOpen U →
      ∀ (σ : ((q : S4) → E.Fiber q)),
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) U →
        ∀ q ∈ U, ∃ τ : ((q : S4) → E.Fiber q),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model E.Fiber)) ∧ (∀ᶠ x in 𝓝 q, τ x = σ x) := by
  intro U hU σ hσ q hq
  obtain ⟨χ, -, hχU⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp (hU.mem_nhds hq)
  let τ : ((q : S4) → E.Fiber q) := fun x => χ x • σ x
  have hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model E.Fiber)) := by
    change ∀ x, ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model E.Fiber)) x
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hs := (hσ x (hχU hx)).contMDiffAt (hU.mem_nhds (hχU hx))
      simpa [τ] using χ.contMDiffAt.smul_section hs
    · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have : y ∉ support χ := fun hy' => hy (subset_closure hy')
        simpa [Function.mem_support] using this
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := SU2Model)
        (E := E.Fiber) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp [τ, hy, Bundle.zeroSection]
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with x hx
  simp [τ, hx]

run_cmd do let err ← IO.getStderr; err.putStrLn "B158:GLOBALIZE_DRAFT:NOT_PASS"; err.flush
private theorem globalize_complex_function
    (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    ∀ (U : Set (S4)), IsOpen U →
      ∀ (f : S4 → ℂ),
        ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ f U →
        ∀ q ∈ U, ∃ g : S4 → ℂ,
          ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ g ∧ (g =ᶠ[𝓝 q] f) := by
  intro U hU f hf q hq
  obtain ⟨χ, -, hχU⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp (hU.mem_nhds hq)
  let g : S4 → ℂ := fun x => χ x • f x
  have hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ g := by
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hfx := (hf x (hχU hx)).contMDiffAt (hU.mem_nhds (hχU hx))
      exact χ.contMDiffAt.smul hfx
    · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have : y ∉ support χ := fun hy' => hy (subset_closure hy')
        simpa [Function.mem_support] using this
      apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp [g, hy]
  refine ⟨g, hg, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with x hx
  simp [g, hx]

run_cmd do let err ← IO.getStderr; err.putStrLn "B158:GLOBAL_COMPLEX_DRAFT:NOT_PASS"; err.flush
private theorem complex_smul_section_at (E : ASDSectors.NativeSU2Bundle.{u} S4) :
    ∀ (f : S4 → ℂ) (σ : ((q : S4) → E.Fiber q))
      (q : S4),
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f q →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, f x • σ x⟩ : TotalSpace SU2Model E.Fiber)) q := by
  intro f σ q hf hσ
  rw [Bundle.contMDiffAt_section] at hσ ⊢
  let e := trivializationAt SU2Model E.Fiber q
  have he : q ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model E.Fiber q
  have hm : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun x => f x • (e ⟨x, σ x⟩).2) q := by
    exact (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := SU2Model)).contMDiff.contMDiffAt.comp q
      (hf.prodMk_space hσ)
  apply hm.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with x hx
  exact ((e.linear ℂ hx).2 (f x) (σ x))

run_cmd do let err ← IO.getStderr; err.putStrLn "B158:COMPLEX_SECTION_DRAFT:NOT_PASS"; err.flush
/-- Local complex Leibniz law, derived from the original globally quantified
law using actual bump-globalized inputs and locality of the same connection. -/
theorem fundamental_local_complex_leibniz (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber)
    (hC : ∀ (f : S4 → ℂ) (σ : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' SU2Model q (σ q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
      A (fun q => f q • σ q) p v = f p • A σ p v + (mvfderiv (𝓡 4) f p v) • σ p) :
    ∀ (U : Set (S4)), IsOpen U →
      ∀ (f : S4 → ℂ) (σ : ((q : S4) → E.Fiber q)),
        ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ f U →
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) U →
        ∀ (q : S4), q ∈ U →
          ∀ v : TangentSpace (𝓡 4) q,
            A (fun x => f x • σ x) q v =
              f q • A σ q v + (mvfderiv (𝓡 4) f q v) • σ q := by
  intro U hU f σ hf hσ q hq v
  obtain ⟨g, hg, hgf⟩ := globalize_complex_function E U hU f hf q hq
  obtain ⟨τ, hτ, hτσ⟩ := globalize_original_section E U hU σ hσ q hq
  have hfat := (hf q hq).contMDiffAt (hU.mem_nhds hq)
  have hσat := (hσ q hq).contMDiffAt (hU.mem_nhds hq)
  have hproduct := complex_smul_section_at E f σ q hfat hσat
  have hglobal := complex_smul_section_at E g τ q hg.contMDiffAt hτ.contMDiffAt
  have hsection : ∀ᶠ x in 𝓝 q, g x • τ x = f x • σ x := by
    filter_upwards [hgf, hτσ] with x hx hy
    rw [hx, hy]
  have hD := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hglobal.mdifferentiableAt (by simp)) (hproduct.mdifferentiableAt (by simp))
    Filter.univ_mem hsection
  have hDσ := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hτ.contMDiffAt.mdifferentiableAt (by simp)) (hσat.mdifferentiableAt (by simp))
    Filter.univ_mem hτσ
  have hder : mvfderiv (𝓡 4) g q = mvfderiv (𝓡 4) f q := by
    unfold mvfderiv
    rw [hgf.mfderiv_eq]
    ext v
    rfl
  have hlaw := hC g τ hg hτ q v
  rw [hD, hDσ, hgf.self_of_nhds, hτσ.self_of_nhds, hder] at hlaw
  exact hlaw

run_cmd do let err ← IO.getStderr; err.putStrLn "B158:COMPLEX_LEIBNIZ_DRAFT:NOT_PASS"; err.flush


private theorem frame_column_smooth (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a : S4) (j : Fin 2) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q
        ((S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ q
          ((EuclideanSpace.basisFun (Fin 2) ℂ) j)))
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hq
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' SU2Model x
        ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) q := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4) (c := (EuclideanSpace.basisFun (Fin 2) ℂ) j) (x := q))
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  congr 1
  rw [e.symmL_apply hx, e.symmL_apply hx]
run_cmd do let err ← IO.getStderr; err.putStrLn "B158:FRAME_COLUMN_DRAFT:NOT_PASS"; err.flush


theorem fundamental_gamma_smooth
    (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞) (a : S4) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun t : TangentBundle (𝓡 4) S4 => fundamentalGamma E A a t.proj t.snd)
      ((fun t : TangentBundle (𝓡 4) S4 => t.proj) ⁻¹'
        (S4LocalTwistedCharts.fundamentalChart E a).baseSet) := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  let frame : Fin 2 → (q : S4) → E.Fiber q := fun j q =>
    e.symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)
  have hlocal := fundamental_connection_local_smooth E A hA e.baseSet e.open_baseSet
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_pi_space.mpr
  intro i
  apply contMDiffAt_pi_space.mpr
  intro j
  have hframe : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) (∞ + 1)
      (fun q => Bundle.TotalSpace.mk' SU2Model q (frame j q)) e.baseSet := by
    simpa [frame, e] using frame_column_smooth E a j
  have hform := (hlocal.contMDiff hframe z.proj hz).contMDiffAt (e.open_baseSet.mem_nhds hz)
  have hp : ContMDiffAt (𝓡 4).tangent (𝓡 4) ∞
      (fun t : TangentBundle (𝓡 4) S4 => t.proj) z :=
    (Bundle.contMDiff_proj (TangentSpace (𝓡 4))).contMDiffAt
  have happ := (hform.comp z hp).clm_bundle_apply contMDiffAt_id
  have hpoint : (⟨z.proj, A (frame j) z.proj z.snd⟩ : TotalSpace SU2Model E.Fiber) ∈ e.source :=
    e.mem_source.mpr hz
  have hchart := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hpoint).contMDiffAt
    (e.open_source.mem_nhds hpoint)
  have hcoord := (hchart.comp z happ).snd
  have hi := (((EuclideanSpace.proj i : SU2Model →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contMDiff.contMDiffAt).comp z hcoord
  apply hi.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt (e.open_baseSet.mem_nhds hz)] with t ht
  change (e.continuousLinearMapAt ℂ t.proj (A (frame j) t.proj t.snd)) i =
    (e ⟨t.proj, A (frame j) t.proj t.snd⟩).2 i
  exact congrArg (fun w : SU2Model => w i)
    (e.continuousLinearMapAt_apply_of_mem ℂ ht (A (frame j) t.proj t.snd))
run_cmd do let err ← IO.getStderr; err.putStrLn "B158:GAMMA_SMOOTH_DRAFT:NOT_PASS"; err.flush


private theorem coordinate_smooth_at (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (σ : (q : S4) → E.Fiber q)
    (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (σ q)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun q => (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ q (σ q)) p := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  have hpoint : (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber) ∈ e.source := e.mem_source.mpr hp
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hpoint).contMDiffAt
    (e.open_source.mem_nhds hpoint)
  have hc := (he.comp p hσ).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.continuousLinearMapAt_apply_of_mem ℂ hq (σ q))

private theorem coordinate_mvfderiv (q : S4) (f : S4 → SU2Model)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) f q)
    (i : Fin 2) (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => f x i) q v = (mvfderiv (𝓡 4) f q v) i := by
  let L := (EuclideanSpace.proj i : SU2Model →L[ℂ] ℂ).restrictScalars ℝ
  have hL : MDifferentiableAt 𝓘(ℝ, SU2Model) 𝓘(ℝ, ℂ) L (f q) :=
    L.differentiableAt.mdifferentiableAt
  have h : mvfderiv (𝓡 4) (L ∘ f) q = L.comp (mvfderiv (𝓡 4) f q) := by
    rw [mvfderiv_comp q hL hf, mvfderiv_eq_fderiv, L.fderiv]
    rfl
  exact congrFun (congrArg DFunLike.coe h) v
run_cmd do let err ← IO.getStderr; err.putStrLn "B158:COORDINATE_HELPERS_DRAFT:NOT_PASS"; err.flush


theorem fundamental_actual_coordinate_expansion
    (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) SU2Model E.Fiber)
    (hC : ∀ (f : S4 → ℂ) (σ : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' SU2Model q (σ q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
      A (fun q => f q • σ q) p v = f p • A σ p v + (mvfderiv (𝓡 4) f p v) • σ p)
    (a : S4) (U : Set S4) (hU : IsOpen U)
    (hsub : U ⊆ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (σ : (q : S4) → E.Fiber q)
    (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (σ q)) U)
    (p : S4) (hp : p ∈ U) (v : TangentSpace (𝓡 4) p) :
    (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p (A σ p v) =
      mvfderiv (𝓡 4) (fun q : S4 => (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ q (σ q)) p v +
      S4NativeSpinBundles.matrixActionComplex (fundamentalGamma E A a p v)
        ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p (σ p)) := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  let frame : Fin 2 → (q : S4) → E.Fiber q := fun j q =>
    e.symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)
  let coord : S4 → SU2Model := fun q => e.continuousLinearMapAt ℂ q (σ q)
  let c : Fin 2 → S4 → ℂ := fun j q => coord q j
  let s : Fin 2 → (q : S4) → E.Fiber q := fun j q => c j q • frame j q
  have hf (q : S4) (hq : q ∈ U) : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ coord q :=
    coordinate_smooth_at E a q (hsub hq) σ ((hσ q hq).contMDiffAt (hU.mem_nhds hq))
  have hc (j : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (c j) U := by
    intro q hq
    apply ContMDiffAt.contMDiffWithinAt
    exact (((EuclideanSpace.proj j : SU2Model →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contMDiff.contMDiffAt).comp q (hf q hq)
  have hframe (j : Fin 2) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (frame j q)) U := by
    exact (frame_column_smooth E a j).mono hsub
  have hs (j : Fin 2) : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q (s j q)) p := by
    exact complex_smul_section_at E (c j) (frame j) p
      ((hc j p hp).contMDiffAt (hU.mem_nhds hp))
      ((hframe j p hp).contMDiffAt (hU.mem_nhds hp))
  have hdecomp : ∀ᶠ q in 𝓝 p, σ q = (s 0 + s 1) q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    have hb : (∑ j : Fin 2, coord q j • (EuclideanSpace.basisFun (Fin 2) ℂ j)) = coord q := by
      simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr (coord q)
    calc
      σ q = e.symmL ℂ q (coord q) := (e.symmL_continuousLinearMapAt (hsub hq) (σ q)).symm
      _ = e.symmL ℂ q (∑ j : Fin 2, coord q j • (EuclideanSpace.basisFun (Fin 2) ℂ j)) := by rw [hb]
      _ = (s 0 + s 1) q := by simp [s, c, frame, Fin.sum_univ_two]
  have hsum : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' SU2Model q ((s 0 + s 1) q)) p := by
    exact (hs 0).add_section (hs 1)
  have hlocal := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (((hσ p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    (hsum.mdifferentiableAt (by simp)) Filter.univ_mem hdecomp
  have hadd := A.isCovariantDerivativeOnUniv.add
    ((hs 0).mdifferentiableAt (by simp)) ((hs 1).mdifferentiableAt (by simp)) (Set.mem_univ p)
  have h0 := fundamental_local_complex_leibniz E A hC U hU (c 0) (frame 0) (hc 0) (hframe 0) p hp v
  have h1 := fundamental_local_complex_leibniz E A hC U hU (c 1) (frame 1) (hc 1) (hframe 1) p hp v
  have hA : A σ p v =
      (c 0 p • A (frame 0) p v + (mvfderiv (𝓡 4) (c 0) p v) • frame 0 p) +
      (c 1 p • A (frame 1) p v + (mvfderiv (𝓡 4) (c 1) p v) • frame 1 p) := by
    rw [hlocal, hadd]
    simp only [ContinuousLinearMap.add_apply]
    rw [h0, h1]
  have hd0 := coordinate_mvfderiv p coord ((hf p hp).mdifferentiableAt (by simp)) 0 v
  have hd1 := coordinate_mvfderiv p coord ((hf p hp).mdifferentiableAt (by simp)) 1 v
  have hb : (∑ j : Fin 2, (mvfderiv (𝓡 4) coord p v) j •
      EuclideanSpace.basisFun (Fin 2) ℂ j) = mvfderiv (𝓡 4) coord p v := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr (mvfderiv (𝓡 4) coord p v)
  rw [hA]
  ext i
  change (e.continuousLinearMapAt ℂ p
    ((c 0 p • A (frame 0) p v + mvfderiv (𝓡 4) (c 0) p v • frame 0 p) +
     (c 1 p • A (frame 1) p v + mvfderiv (𝓡 4) (c 1) p v • frame 1 p))) i = _
  simp only [map_add, map_smul, frame, e.continuousLinearMapAt_symmL (hsub hp)]
  change _ = (mvfderiv (𝓡 4) coord p v) i + _
  rw [hd0, hd1]
  fin_cases i <;>
    simp [S4NativeSpinBundles.matrixActionComplex, fundamentalGamma, frame, coord, c,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, e] <;> ring
run_cmd do let err ← IO.getStderr; err.putStrLn "B158:EXPANSION_DRAFT:NOT_PASS"; err.flush

end KnotHolonomy.ProofExecution20261113.S4FundamentalConnectionCoordinates
