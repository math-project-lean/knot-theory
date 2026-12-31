import Mathlib.Geometry.Manifold.PartitionOfUnity
import KnotHolonomy.ProofExecution20261113.S4FundamentalUnitaryColumns

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013
open scoped BigOperators Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeUnitaryFrameNormalizesItsOwnDeterminant

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B801:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8bb2f5933e74_B801_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B801" then
    IO.FS.withFile "B801_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

open Filter ASDSectors
open scoped _root_.Topology

private abbrev S4 := S4StereographicMetric.S4

private abbrev SmoothSectionAt (E : NativeSU2Bundle.{u} S4)
    (s : (p : S4) → E.Fiber p) (q : S4) :=
  ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
    (fun p => TotalSpace.mk' SU2Model p (s p)) q

private abbrev SmoothSectionOn (E : NativeSU2Bundle.{u} S4)
    (s : (p : S4) → E.Fiber p) (O : Set S4) :=
  ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
    (fun p => TotalSpace.mk' SU2Model p (s p)) O

private theorem smooth_complex_smul_at (E : NativeSU2Bundle.{u} S4)
    (f : S4 → ℂ) (s : (p : S4) → E.Fiber p) (q : S4)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f q)
    (hs : SmoothSectionAt E s q) :
    SmoothSectionAt E (fun p => f p • s p) q := by
  change ContMDiffAt _ _ _ (fun p => TotalSpace.mk' SU2Model p (s p)) q at hs
  change ContMDiffAt _ _ _ (fun p => TotalSpace.mk' SU2Model p (f p • s p)) q
  rw [Bundle.contMDiffAt_section] at hs ⊢
  let e := trivializationAt SU2Model E.Fiber q
  have he : q ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model E.Fiber q
  have hm : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun x => f x • (e ⟨x, s x⟩).2) q :=
    (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := SU2Model)).contMDiff.contMDiffAt.comp q
      (hf.prodMk_space hs)
  apply hm.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with x hx
  exact (e.linear ℂ hx).2 (f x) (s x)

private theorem smooth_cutoff_section (E : NativeSU2Bundle.{u} S4)
    (O : Set S4) (hO : IsOpen O) {q : S4}
    (χ : SmoothBumpFunction (𝓡 4) q) (hχ : tsupport χ ⊆ O)
    (s : (p : S4) → E.Fiber p) (hs : SmoothSectionOn E s O) :
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p => TotalSpace.mk' SU2Model p (χ p • s p)) := by
  intro p
  by_cases hp : p ∈ tsupport χ
  · exact χ.contMDiff.contMDiffAt.smul_section
      ((hs p (hχ hp)).contMDiffAt (hO.mem_nhds (hχ hp)))
  · have hz : ∀ᶠ x in 𝓝 p, χ x = 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp] with x hx
      have hx' : x ∉ Function.support χ := fun h => hx (subset_closure h)
      simpa only [Function.mem_support, not_not] using hx'
    have hzero := Bundle.contMDiffAt_zeroSection
      (IB := 𝓡 4) (F := SU2Model) (E := E.Fiber) (n := ∞) ℝ (x := p)
    apply hzero.congr_of_eventuallyEq
    filter_upwards [hz] with x hx
    simp [hx, Bundle.zeroSection]

run_cmd recordBoundary "NATIVE_SECTION_CUTOFF"

private theorem smooth_inner_at (E : NativeSU2Bundle.{u} S4)
    (s t : (p : S4) → E.Fiber p) (q : S4)
    (hs : SmoothSectionAt E s q) (ht : SmoothSectionAt E t q) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => inner ℂ (s p) (t p)) q := by
  have hi := smooth_complex_smul_at E (fun _ => Complex.I) t q contMDiffAt_const ht
  have smoothNorm (v : (p : S4) → E.Fiber p) (hv : SmoothSectionAt E v q) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => ((‖v p‖ ^ 2 : ℝ) : ℂ)) q :=
    Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp q
      (E.normSquare_smooth.contMDiffAt.comp q hv)
  have h1 := smoothNorm (fun p => s p + t p) (hs.add_section ht)
  have h2 := smoothNorm (fun p => s p - t p) (hs.sub_section ht)
  have h3 := smoothNorm (fun p => s p - Complex.I • t p) (hs.sub_section hi)
  have h4 := smoothNorm (fun p => s p + Complex.I • t p) (hs.add_section hi)
  have smoothMul (f g : S4 → ℂ) (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f q)
      (hg : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ g q) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => f p * g p) q :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ) (n := ∞)).contMDiff.contMDiffAt.comp q
      (hf.prodMk_space hg)
  have hImag := smoothMul _ (fun _ => Complex.I) (h3.sub h4) contMDiffAt_const
  have hpol : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun p => (((‖s p + t p‖ ^ 2 : ℝ) : ℂ) - ((‖s p - t p‖ ^ 2 : ℝ) : ℂ) +
        (((‖s p - Complex.I • t p‖ ^ 2 : ℝ) : ℂ) -
          ((‖s p + Complex.I • t p‖ ^ 2 : ℝ) : ℂ)) * Complex.I) / 4) q := by
    simpa only [div_eq_mul_inv, Pi.add_apply] using
      smoothMul _ (fun _ => (4 : ℂ)⁻¹) ((h1.sub h2).add hImag) contMDiffAt_const
  apply hpol.congr_of_eventuallyEq
  filter_upwards with p
  have hI : (RCLike.I : ℂ) = Complex.I := rfl
  have h := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (s p) (t p)
  rw [hI] at h
  push_cast at h ⊢
  exact h

private theorem second_column_scale (E : NativeSU2Bundle.{u} S4)
    (q : S4) (v w : E.Fiber q) (c : ℂ) :
    E.determinant q ![v, c • w] = c * E.determinant q ![v, w] := by
  let D := (E.determinant q).toAlternatingMap
  have hc : Function.update (![v, w] : Fin 2 → E.Fiber q) 1 (c • w) = ![v, c • w] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have hw : Function.update (![v, w] : Fin 2 → E.Fiber q) 1 w = ![v, w] := by
    funext i
    fin_cases i <;> simp [Function.update]
  simpa [D, hc, hw, smul_eq_mul] using D.map_update_smul ![v, w] 1 c w

private theorem native_orthonormal_reconstruction (E : NativeSU2Bundle.{u} S4)
    (q : S4) (v : Fin 2 → E.Fiber q) (hv : Orthonormal ℂ v) (w : E.Fiber q) :
    (∑ i : Fin 2, inner ℂ (v i) w • v i) = w := by
  let ref := fun i : Fin 2 => S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E q i q
  have hmem : q ∈ (S4LocalTwistedCharts.fundamentalChart E q).baseSet :=
    mem_baseSet_trivializationAt SU2Model E.Fiber q
  have href : Orthonormal ℂ ref ∧
      ∀ z : E.Fiber q, (∑ i : Fin 2, inner ℂ (ref i) z • ref i) = z :=
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns_spec E q).2 q hmem
  have hrefSpan : ⊤ ≤ Submodule.span ℂ (range ref) := by
    intro z _
    have hz : (∑ i : Fin 2, inner ℂ (ref i) z • ref i) ∈ Submodule.span ℂ (range ref) :=
      Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rwa [href.2 z] at hz
  let b : Module.Basis (Fin 2) ℂ (E.Fiber q) :=
    Module.Basis.mk href.1.linearIndependent hrefSpan
  let _ : FiniteDimensional ℂ (E.Fiber q) := Module.Finite.of_basis b
  have hdim : Fintype.card (Fin 2) = Module.finrank ℂ (E.Fiber q) :=
    (Module.finrank_eq_card_basis b).symm
  have hvSpan : ⊤ ≤ Submodule.span ℂ (range v) :=
    (hv.linearIndependent.span_eq_top_of_card_eq_finrank hdim).ge
  simpa only [OrthonormalBasis.coe_mk] using (OrthonormalBasis.mk hv hvSpan).sum_repr' w

run_cmd recordBoundary "ORIGINAL_PAIRING_AND_FIBRE_ALGEBRA"

theorem the_same_native_hermitian_pair_and_determinant_are_smooth_on_open :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4),
  let S := S4StereographicMetric.S4;
  let F := ASDSectors.SU2Model;
  let SmoothOn := fun (O : Set S) (s : (q : S) → E.Fiber q) =>
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
      (fun q => Bundle.TotalSpace.mk' F q (s q)) O;
  ∀ (O : Set S) (s t : (q : S) → E.Fiber q),
    IsOpen O → SmoothOn O s → SmoothOn O t →
    let ζ := fun q => E.determinant q ![s q, t q];
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => inner ℂ (s q) (t q)) O ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ ζ O := by
  intro E S F SmoothOn O s t hO hs ht ζ
  have hAt (q : S) (hq : q ∈ O) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => inner ℂ (s p) (t p)) q ∧
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ ζ q := by
    obtain ⟨χ, -, hχ⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp (hO.mem_nhds hq)
    let sχ := fun p => χ p • s p
    let tχ := fun p => χ p • t p
    have hsχ := smooth_cutoff_section E O hO χ hχ s hs
    have htχ := smooth_cutoff_section E O hO χ hχ t ht
    constructor
    · apply (smooth_inner_at E sχ tχ q hsχ.contMDiffAt htχ.contMDiffAt).congr_of_eventuallyEq
      filter_upwards [χ.eventuallyEq_one] with p hp
      change χ p = (1 : ℝ) at hp
      simp [sχ, tχ, hp]
    · apply (E.determinant_smooth sχ tχ hsχ htχ).contMDiffAt.congr_of_eventuallyEq
      filter_upwards [χ.eventuallyEq_one] with p hp
      change χ p = (1 : ℝ) at hp
      simp [ζ, sχ, tχ, hp]
  exact ⟨fun q hq => (hAt q hq).1.contMDiffWithinAt,
    fun q hq => (hAt q hq).2.contMDiffWithinAt⟩

run_cmd recordBoundary "OPEN_NATIVE_HERMITIAN_AND_DETERMINANT"

theorem the_same_native_unitary_frame_normalizes_its_own_determinant :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4),
  let S := S4StereographicMetric.S4;
  let F := ASDSectors.SU2Model;
  let SmoothOn := fun (O : Set S) (s : (q : S) → E.Fiber q) =>
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
      (fun q => Bundle.TotalSpace.mk' F q (s q)) O;
  ∀ (O : Set S) (s t : (q : S) → E.Fiber q),
    IsOpen O → SmoothOn O s → SmoothOn O t →
    let ζ := fun q => E.determinant q ![s q, t q];
    (∀ q ∈ O, Orthonormal ℂ (![s q, t q] : Fin 2 → E.Fiber q)) →
    let t₁ := fun q => (ζ q)⁻¹ • t q;
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ ζ O ∧ SmoothOn O t₁ ∧
      ∀ q ∈ O,
        ‖ζ q‖ = 1 ∧
        let e : Fin 2 → E.Fiber q := ![s q, t₁ q];
        Orthonormal ℂ e ∧ E.determinant q e = 1 ∧
        ∀ v : E.Fiber q, (∑ i : Fin 2, inner ℂ (e i) v • e i) = v := by
  intro E S F SmoothOn O s t hO hs ht ζ hunit t₁
  have hζ : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ ζ O :=
    (the_same_native_hermitian_pair_and_determinant_are_smooth_on_open E O s t hO hs ht).2
  have hsUnit (q : S) (hq : q ∈ O) : ‖s q‖ = 1 := by
    simpa using (hunit q hq).norm_eq_one (0 : Fin 2)
  have htUnit (q : S) (hq : q ∈ O) : ‖t q‖ = 1 := by
    simpa using (hunit q hq).norm_eq_one (1 : Fin 2)
  have hst (q : S) (hq : q ∈ O) : inner ℂ (s q) (t q) = 0 := by
    simpa using (orthonormal_iff_ite.mp (hunit q hq)) (0 : Fin 2) 1
  have hts (q : S) (hq : q ∈ O) : inner ℂ (t q) (s q) = 0 := by
    simpa using (orthonormal_iff_ite.mp (hunit q hq)) (1 : Fin 2) 0
  have hnorm (q : S) (hq : q ∈ O) : ‖ζ q‖ = 1 := by
    have hsq : ‖ζ q‖ ^ 2 = 1 := by
      simpa [ζ, hsUnit q hq, htUnit q hq, hst q hq] using
        E.determinant_normalized q (s q) (t q)
    nlinarith [norm_nonneg (ζ q)]
  have hne (q : S) (hq : q ∈ O) : ζ q ≠ 0 := by
    intro hz
    simpa [hz] using hnorm q hq
  have hSmooth : SmoothOn O t₁ := by
    intro q hq
    apply ContMDiffAt.contMDiffWithinAt
    have hqO := hO.mem_nhds hq
    have hInv : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => (ζ p)⁻¹) q :=
      (contDiffAt_inv ℝ (hne q hq)).contMDiffAt.comp q ((hζ q hq).contMDiffAt hqO)
    exact smooth_complex_smul_at E (fun p => (ζ p)⁻¹) t q hInv ((ht q hq).contMDiffAt hqO)
  refine ⟨hζ, hSmooth, fun q hq => ⟨hnorm q hq, ?_⟩⟩
  let e : Fin 2 → E.Fiber q := ![s q, t₁ q]
  have ht₁ : ‖t₁ q‖ = 1 := by
    change ‖(ζ q)⁻¹ • t q‖ = 1
    rw [norm_smul, norm_inv, hnorm q hq, htUnit q hq, inv_one, mul_one]
  have hst₁ : inner ℂ (s q) (t₁ q) = 0 := by
    simp [t₁, inner_smul_right, hst q hq]
  have ht₁s : inner ℂ (t₁ q) (s q) = 0 := by
    simp [t₁, inner_smul_left, hts q hq]
  have he : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [e, inner_self_eq_norm_sq_to_K, hsUnit q hq, ht₁, hst₁, ht₁s]
  have hdet : E.determinant q e = 1 := by
    calc
      E.determinant q e = (ζ q)⁻¹ * ζ q :=
        second_column_scale E q (s q) (t q) ((ζ q)⁻¹)
      _ = 1 := inv_mul_cancel₀ (hne q hq)
  exact ⟨he, hdet, native_orthonormal_reconstruction E q e he⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalNativeUnitaryFrameNormalizesItsOwnDeterminant
