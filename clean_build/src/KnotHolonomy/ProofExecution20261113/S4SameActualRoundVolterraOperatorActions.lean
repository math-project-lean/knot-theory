import KnotHolonomy.ProofExecution20261113.S4SameRoundKernelSchurVolterraAction
import KnotHolonomy.ProofExecution20261113.S4SameProjectedVolterraResolvent
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
open MeasureTheory Set Filter Function KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameActualRoundVolterraOperatorActions


private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B680:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6df45a8eb424_B680_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B680" then
    IO.FS.withFile "B680_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

universe u v

private abbrev band : Set ℝ := Ioc 0 1

private abbrev timeMeasure (t : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioo 0 t)

section
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]

private abbrev Kernel (X : Type u) (F : Type v) [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  ℝ → X × X → F →L[ℂ] F

private abbrev Operator (μ : Measure X) (F : Type v) [NormedAddCommGroup F]
    [NormedSpace ℂ F] :=
  ℝ → Lp F 2 μ →L[ℂ] Lp F 2 μ

private abbrev massScale (μ : Measure X) := max 1 (μ.real (univ : Set X))

private abbrev jointKernel (K : Kernel X F) : Prop :=
  ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) {p | p.1 ∈ band}

private abbrev projectedKernel (P : X → F →L[ℂ] F) (K : Kernel X F) : Prop :=
  ∀ t ∈ band, ∀ x y : X, (P x).comp (K t (x,y)) = K t (x,y) ∧
    (K t (x,y)).comp (P y) = K t (x,y)

private abbrev kernelPair (K R : Kernel X F) (t : ℝ) (w : X × X) (p : ℝ × X) :=
  (K (t-p.1) (w.1,p.2)).comp (R p.1 (p.2,w.2))

private abbrev kernelJoin (μ : Measure X) (K R : Kernel X F) (t : ℝ) (w : X × X) :=
  ∫ s, ∫ z : X, kernelPair K R t w (s,z) ∂μ ∂(timeMeasure t)

private abbrev kernelRead (μ : Measure X) [IsFiniteMeasure μ]
    (K : Kernel X F) (A : Operator μ F) : Prop :=
  ∀ t ∈ band, ∀ f : Lp F 2 μ, ∃ g : C(X,F),
    (∀ x : X, Integrable (fun y : X => K t (x,y) (f y)) μ ∧
      g x = ∫ y : X, K t (x,y) (f y) ∂μ) ∧ ContinuousMap.toLp 2 μ ℂ g = A t f

private abbrev rowBound (μ : Measure X) (K : Kernel X F) (a : ℝ) : Prop :=
  ∀ t ∈ band, ∀ x : X, (∫ y : X, ‖K t (x,y)‖ ∂μ) ≤ a

private abbrev colBound (μ : Measure X) (K : Kernel X F) (a : ℝ) : Prop :=
  ∀ t ∈ band, ∀ y : X, (∫ x : X, ‖K t (x,y)‖ ∂μ) ≤ a

private abbrev SchurActions (μ : Measure X) [IsFiniteMeasure μ]
    (P : X → F →L[ℂ] F) (Q : Lp F 2 μ →L[ℂ] Lp F 2 μ) : Prop :=
  ∀ (K : Kernel X F) (r c : ℝ), 0 ≤ r → 0 ≤ c → jointKernel K →
    projectedKernel P K → rowBound μ K r → colBound μ K c →
    ∃ A : Operator μ F, kernelRead μ K A ∧ ContinuousOn A band ∧
      ∀ t ∈ band, ‖A t‖ ≤ Real.sqrt (r*c) ∧ (A t).comp Q = A t ∧ Q.comp (A t) = A t

private abbrev VolterraComposition (μ : Measure X) [IsFiniteMeasure μ] : Prop :=
  ∀ (K R : Kernel X F) (A B C : Operator μ F) (a b r q : ℝ),
    0 ≤ a → 0 ≤ b → 0 ≤ r → 0 ≤ q → jointKernel K → jointKernel R →
    kernelRead μ K A → kernelRead μ R B → kernelRead μ (kernelJoin μ K R) C →
    ContinuousOn A band → ContinuousOn B band →
    (∀ t ∈ band, ‖A t‖ ≤ a ∧ ‖B t‖ ≤ b) → rowBound μ K r →
    (∀ t ∈ band, ∀ w : X × X, ‖R t w‖ ≤ q) →
    (∀ t ∈ band, ∀ w : X × X,
      Integrable (kernelPair K R t w) ((timeMeasure t).prod μ)) →
    ∀ t ∈ band, ∀ f : Lp F 2 μ,
      Integrable (fun s : ℝ => A (t-s) (B s f)) (timeMeasure t) ∧
      C t f = ∫ s, A (t-s) (B s f) ∂(timeMeasure t)

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private theorem continuous_slice {K : Kernel X F} (hK : jointKernel K)
    {t : ℝ} (ht : t ∈ band) : Continuous (K t) :=
  continuousOn_univ.mp (hK.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ht))

omit [SecondCountableTopology X] in
private theorem norm_integral_le_mass (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → F →L[ℂ] F) (hg : Continuous g) {D : ℝ}
    (hD : 0 ≤ D) (hb : ∀ x, ‖g x‖ ≤ D) :
    (∫ x, ‖g x‖ ∂μ) ≤ D * massScale μ := by
  have hgi : Integrable (fun x => ‖g x‖) μ :=
    hg.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ _x : X, D ∂μ := integral_mono hgi (integrable_const D) hb
    _ = D * μ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hD

omit [SecondCountableTopology X] in
private theorem both_schur_bounds (μ : Measure X) [IsFiniteMeasure μ]
    {K : Kernel X F} (hK : jointKernel K) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t ∈ band, ∀ w : X × X, ‖K t w‖ ≤ D) :
    rowBound μ K (D * massScale μ) ∧ colBound μ K (D * massScale μ) := by
  constructor
  · intro t ht x
    exact norm_integral_le_mass μ (fun y => K t (x,y))
      ((continuous_slice hK ht).comp (continuous_const.prodMk continuous_id)) hD (fun y => hb t ht (x,y))
  · intro t ht y
    exact norm_integral_le_mass μ (fun x => K t (x,y))
      ((continuous_slice hK ht).comp (continuous_id.prodMk continuous_const)) hD (fun x => hb t ht (x,y))

private theorem same_kernel_actions_at (μ : Measure X) [IsFiniteMeasure μ]
    {K L : Kernel X F} {A B : Operator μ F} (hA : kernelRead μ K A) (hB : kernelRead μ L B)
    {t : ℝ} (ht : t ∈ band) (hKL : ∀ w : X × X, K t w = L t w) :
    A t = B t := by
  ext f
  obtain ⟨g,hg,heqg⟩ := hA t ht f
  obtain ⟨h,hh,heqh⟩ := hB t ht f
  have heq : g = h := by
    ext x
    rw [(hg x).2, (hh x).2]
    exact integral_congr_ae (ae_of_all _ fun y => congrArg (fun Kx : F →L[ℂ] F => Kx (f y)) (hKL (x,y)))
  rw [← heqg, ← heqh, heq]

private theorem action_norm_from_slice (μ : Measure X) [IsFiniteMeasure μ]
    {P : X → F →L[ℂ] F} {Q : Lp F 2 μ →L[ℂ] Lp F 2 μ}
    (hSchur : SchurActions μ P Q) {K : Kernel X F} {A : Operator μ F}
    (hK : jointKernel K) (hProj : projectedKernel P K) (hRead : kernelRead μ K A)
    {t : ℝ} (ht : t ∈ band) {D : ℝ} (hD : 0 ≤ D) (hbd : ∀ w, ‖K t w‖ ≤ D) :
    ‖A t‖ ≤ D * massScale μ := by
  let L : Kernel X F := fun _ w => K t w
  have hL : jointKernel L := ((continuous_slice hK ht).comp continuous_snd).continuousOn
  have hLP : projectedKernel P L := fun _ _ x y => hProj t ht x y
  have hMass : 0 ≤ massScale μ := le_trans zero_le_one (le_max_left _ _)
  have hD' := mul_nonneg hD hMass
  have hBounds := both_schur_bounds μ hL hD (fun _ _ w => hbd w)
  obtain ⟨B, hReadB, _, hB⟩ := hSchur L (D * massScale μ) (D * massScale μ)
    hD' hD' hL hLP hBounds.1 hBounds.2
  have hEq := same_kernel_actions_at μ hRead hReadB ht (fun _ => rfl)
  simpa only [hEq, Real.sqrt_mul_self hD'] using (hB t ht).1

run_cmd recordBoundary "SAME_READOUT_SLICE_NORM"

omit [SecondCountableTopology X] in
private theorem norm_integral_add_bound (μ : Measure X) [IsFiniteMeasure μ]
    (g h k : X → F →L[ℂ] F) (hg : Continuous g) (hh : Continuous h) (hk : Continuous k)
    (hSum : ∀ x, k x = g x + h x) {A B : ℝ}
    (hA : (∫ x, ‖g x‖ ∂μ) ≤ A) (hB : (∫ x, ‖h x‖ ∂μ) ≤ B) :
    (∫ x, ‖k x‖ ∂μ) ≤ A+B := by
  have hi (f : X → F →L[ℂ] F) (hf : Continuous f) : Integrable (fun x => ‖f x‖) μ :=
    hf.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ x, ‖g x‖ + ‖h x‖ ∂μ :=
      integral_mono (hi k hk) ((hi g hg).add (hi h hh))
        (fun x => by rw [hSum x]; exact norm_add_le _ _)
    _ = (∫ x, ‖g x‖ ∂μ) + (∫ x, ‖h x‖ ∂μ) := integral_add (hi g hg) (hi h hh)
    _ ≤ _ := add_le_add hA hB

private theorem read_sum_at (μ : Measure X) [IsFiniteMeasure μ]
    {G H K : Kernel X F} {A B C : Operator μ F} (hA : kernelRead μ G A)
    (hB : kernelRead μ H B) (hC : kernelRead μ K C) {t : ℝ} (ht : t ∈ band)
    (hSum : ∀ w, K t w = G t w + H t w) (f : Lp F 2 μ) :
    C t f = A t f + B t f := by
  obtain ⟨g,hg,eg⟩ := hA t ht f
  obtain ⟨h,hh,eh⟩ := hB t ht f
  obtain ⟨k,hk,ek⟩ := hC t ht f
  have heq : k = g + h := by
    ext x
    change k x = g x + h x
    rw [(hk x).2, (hg x).2, (hh x).2, ← integral_add (hg x).1 (hh x).1]
    exact integral_congr_ae (ae_of_all _ fun y => by
      change K t (x,y) (f y) = G t (x,y) (f y) + H t (x,y) (f y)
      rw [hSum (x,y), add_apply])
  rw [← ek, heq, map_add, eg, eh]

private theorem read_cancel_at (μ : Measure X) [IsFiniteMeasure μ]
    {G H K : Kernel X F} {A B C : Operator μ F} (hA : kernelRead μ G A)
    (hB : kernelRead μ H B) (hC : kernelRead μ K C) {t : ℝ} (ht : t ∈ band)
    (hZero : ∀ w, G t w + H t w + K t w = 0) (f : Lp F 2 μ) :
    A t f + B t f + C t f = 0 := by
  obtain ⟨g,hg,eg⟩ := hA t ht f
  obtain ⟨h,hh,eh⟩ := hB t ht f
  obtain ⟨k,hk,ek⟩ := hC t ht f
  have heq : g + h + k = 0 := by
    ext x
    change g x + h x + k x = 0
    calc
      _ = ∫ y, (G t (x,y) (f y) + H t (x,y) (f y)) + K t (x,y) (f y) ∂μ := by
        have hgh : Integrable (fun y => G t (x,y) (f y) + H t (x,y) (f y)) μ :=
          (hg x).1.add (hh x).1
        rw [integral_add hgh (hk x).1, integral_add (hg x).1 (hh x).1, ← (hg x).2, ← (hh x).2, ← (hk x).2]
      _ = ∫ _y : X, (0 : F) ∂μ := by
        exact integral_congr_ae (ae_of_all _ fun y => by
          have hy := congrArg (fun a : F →L[ℂ] F => a (f y)) (hZero (x,y))
          simpa only [add_apply, zero_apply] using hy)
      _ = 0 := integral_zero X F
  have hh0 := congrArg (ContinuousMap.toLp 2 μ ℂ) heq
  simpa only [map_add, map_zero, eg, eh, ek] using hh0

run_cmd recordBoundary "BOCHNER_READOUT_LINEARITY"

private theorem assemble_same_actions (μ : Measure X) [IsFiniteMeasure μ]
    (P : X → F →L[ℂ] F) (Q : Lp F 2 μ →L[ℂ] Lp F 2 μ)
    (hSchur : SchurActions μ P Q) (hV : VolterraComposition (F := F) μ)
    (H R S K : Kernel X F) (a c b : ℝ) (m : ℕ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hH : jointKernel H) (hR : jointKernel R) (hS : jointKernel S) (hK : jointKernel K)
    (hPH : projectedKernel P H) (hPR : projectedKernel P R)
    (hPS : projectedKernel P S) (hPK : projectedKernel P K)
    (hHrow : rowBound μ H a) (hHcol : colBound μ H c)
    (hRrate : ∀ t ∈ band, ∀ w, ‖R t w‖ ≤ b*t^m)
    (hResidual : ∀ t ∈ band, ∀ w,
      Integrable (kernelPair R S t w) ((timeMeasure t).prod μ) ∧
      Integrable (kernelPair H S t w) ((timeMeasure t).prod μ) ∧
      R t w + S t w + kernelJoin μ R S t w = 0 ∧
      K t w = H t w + kernelJoin μ H S t w ∧
      ‖S t w‖ ≤ (b * Real.exp (b*massScale μ)) * t^m ∧
      ‖K t w - H t w‖ ≤ (a*b*Real.exp (b*massScale μ)) * t^(m+1)) :
    ∃ (AH AR AS AK : Operator μ F),
      kernelRead μ H AH ∧ kernelRead μ R AR ∧ kernelRead μ S AS ∧ kernelRead μ K AK ∧
      ContinuousOn AH band ∧ ContinuousOn AR band ∧ ContinuousOn AS band ∧ ContinuousOn AK band ∧
      (∀ t ∈ band,
        ‖AH t‖ ≤ Real.sqrt (a*c) ∧ ‖AR t‖ ≤ (b*massScale μ) * t^m ∧
        ‖AS t‖ ≤ ((b * Real.exp (b*massScale μ))*massScale μ) * t^m ∧
        (AH t).comp Q = AH t ∧ Q.comp (AH t) = AH t ∧
        (AR t).comp Q = AR t ∧ Q.comp (AR t) = AR t ∧
        (AS t).comp Q = AS t ∧ Q.comp (AS t) = AS t ∧
        (AK t).comp Q = AK t ∧ Q.comp (AK t) = AK t) ∧
      ∀ t ∈ band, ∀ f : Lp F 2 μ,
        Integrable (fun s => AR (t-s) (AS s f)) (timeMeasure t) ∧
        Integrable (fun s => AH (t-s) (AS s f)) (timeMeasure t) ∧
        AR t f + AS t f + (∫ s, AR (t-s) (AS s f) ∂(timeMeasure t)) = 0 ∧
        AK t f = AH t f + (∫ s, AH (t-s) (AS s f) ∂(timeMeasure t)) := by
  let vol := massScale μ
  have hv : 0 ≤ vol := le_trans zero_le_one (le_max_left _ _)
  let Cs := b * Real.exp (b*vol)
  let Ch := a*b*Real.exp (b*vol)
  have hCs : 0 ≤ Cs := mul_nonneg hb (Real.exp_pos _).le
  have hCh : 0 ≤ Ch := mul_nonneg (mul_nonneg ha hb) (Real.exp_pos _).le
  let HS := kernelJoin μ H S
  let RS := kernelJoin μ R S
  have hHSe (t : ℝ) (ht : t ∈ band) (w : X × X) : HS t w = K t w - H t w := by
    have he := (hResidual t ht w).2.2.2.1
    change K t w = H t w + HS t w at he
    rw [he]
    abel
  have hRSe (t : ℝ) (ht : t ∈ band) (w : X × X) : RS t w = -(R t w + S t w) := by
    have he := (hResidual t ht w).2.2.1
    change R t w + S t w + RS t w = 0 at he
    calc
      _ = -(R t w + S t w) + (R t w + S t w + RS t w) := by abel
      _ = _ := by rw [he, add_zero]
  have hHS : jointKernel HS := (hK.sub hH).congr (fun w hw => (hHSe w.1 hw w.2))
  have hRS : jointKernel RS := (hR.add hS).neg.congr (fun w hw => hRSe w.1 hw w.2)
  have hPHS : projectedKernel P HS := by
    intro t ht x y
    rw [hHSe t ht (x,y), ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      (hPK t ht x y).1, (hPH t ht x y).1, (hPK t ht x y).2, (hPH t ht x y).2]
    exact ⟨rfl,rfl⟩
  have hPRS : projectedKernel P RS := by
    intro t ht x y
    rw [hRSe t ht (x,y), ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
      (hPR t ht x y).1, (hPS t ht x y).1, (hPR t ht x y).2, (hPS t ht x y).2]
    exact ⟨rfl,rfl⟩
  have hSrate (t : ℝ) (ht : t ∈ band) (w : X × X) : ‖S t w‖ ≤ Cs*t^m :=
    (hResidual t ht w).2.2.2.2.1
  have hRsup (t : ℝ) (ht : t ∈ band) (w : X × X) : ‖R t w‖ ≤ b :=
    (hRrate t ht w).trans (mul_le_of_le_one_right hb (pow_le_one₀ ht.1.le ht.2))
  have hSsup (t : ℝ) (ht : t ∈ band) (w : X × X) : ‖S t w‖ ≤ Cs :=
    (hSrate t ht w).trans (mul_le_of_le_one_right hCs (pow_le_one₀ ht.1.le ht.2))
  have hHSsup (t : ℝ) (ht : t ∈ band) (w : X × X) : ‖HS t w‖ ≤ Ch := by
    rw [hHSe t ht w]
    exact ((hResidual t ht w).2.2.2.2.2).trans
      (mul_le_of_le_one_right hCh (pow_le_one₀ ht.1.le ht.2))
  have hRSsup (t : ℝ) (ht : t ∈ band) (w : X × X) : ‖RS t w‖ ≤ b + Cs := by
    rw [hRSe t ht w, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add (hRsup t ht w) (hSsup t ht w))
  have br := both_schur_bounds μ hR hb hRsup
  have bs := both_schur_bounds μ hS hCs hSsup
  have bhs := both_schur_bounds μ hHS hCh hHSsup
  have brs := both_schur_bounds μ hRS (add_nonneg hb hCs) hRSsup
  have hKrow : rowBound μ K (a + Ch*vol) := by
    intro t ht x
    have hcH := (continuous_slice hH ht).comp ((continuous_const : Continuous (fun _ : X => x)).prodMk continuous_id)
    have hcHS := (continuous_slice hHS ht).comp ((continuous_const : Continuous (fun _ : X => x)).prodMk continuous_id)
    have hcK := (continuous_slice hK ht).comp ((continuous_const : Continuous (fun _ : X => x)).prodMk continuous_id)
    exact norm_integral_add_bound μ (fun y => H t (x,y)) (fun y => HS t (x,y))
      (fun y => K t (x,y)) hcH hcHS hcK
      (fun y => (hResidual t ht (x,y)).2.2.2.1) (hHrow t ht x) (bhs.1 t ht x)
  have hKcol : colBound μ K (c + Ch*vol) := by
    intro t ht y
    have hcH := (continuous_slice hH ht).comp (continuous_id.prodMk (continuous_const : Continuous (fun _ : X => y)))
    have hcHS := (continuous_slice hHS ht).comp (continuous_id.prodMk (continuous_const : Continuous (fun _ : X => y)))
    have hcK := (continuous_slice hK ht).comp (continuous_id.prodMk (continuous_const : Continuous (fun _ : X => y)))
    exact norm_integral_add_bound μ (fun x => H t (x,y)) (fun x => HS t (x,y))
      (fun x => K t (x,y)) hcH hcHS hcK
      (fun x => (hResidual t ht (x,y)).2.2.2.1) (hHcol t ht y) (bhs.2 t ht y)
  let Dr := b*vol
  let Ds := Cs*vol
  let Dhs := Ch*vol
  let Drs := (b+Cs)*vol
  have hDr : 0 ≤ Dr := mul_nonneg hb hv
  have hDs : 0 ≤ Ds := mul_nonneg hCs hv
  have hDhs : 0 ≤ Dhs := mul_nonneg hCh hv
  have hDrs : 0 ≤ Drs := mul_nonneg (add_nonneg hb hCs) hv
  obtain ⟨AH, hReadH, hcAH, hAH⟩ := hSchur H a c ha hc hH hPH hHrow hHcol
  obtain ⟨AR, hReadR, hcAR, hAR⟩ := hSchur R Dr Dr hDr hDr hR hPR br.1 br.2
  obtain ⟨AS, hReadS, hcAS, hAS⟩ := hSchur S Ds Ds hDs hDs hS hPS bs.1 bs.2
  obtain ⟨AK, hReadK, hcAK, hAK⟩ := hSchur K (a+Dhs) (c+Dhs)
    (add_nonneg ha hDhs) (add_nonneg hc hDhs) hK hPK hKrow hKcol
  obtain ⟨AHS, hReadHS, _, _⟩ := hSchur HS Dhs Dhs hDhs hDhs hHS hPHS bhs.1 bhs.2
  obtain ⟨ARS, hReadRS, _, _⟩ := hSchur RS Drs Drs hDrs hDrs hRS hPRS brs.1 brs.2
  have hARu (t : ℝ) (ht : t ∈ band) : ‖AR t‖ ≤ Dr := by
    simpa only [Real.sqrt_mul_self hDr] using (hAR t ht).1
  have hASu (t : ℝ) (ht : t ∈ band) : ‖AS t‖ ≤ Ds := by
    simpa only [Real.sqrt_mul_self hDs] using (hAS t ht).1
  have hConvRS := hV R S AR AS ARS Dr Ds Dr Cs hDr hDs hDr hCs hR hS
    hReadR hReadS hReadRS hcAR hcAS (fun t ht => ⟨hARu t ht, hASu t ht⟩) br.1 hSsup
    (fun t ht w => (hResidual t ht w).1)
  have hConvHS := hV H S AH AS AHS (Real.sqrt (a*c)) Ds a Cs (Real.sqrt_nonneg _) hDs ha hCs hH hS
    hReadH hReadS hReadHS hcAH hcAS (fun t ht => ⟨(hAH t ht).1, hASu t ht⟩) hHrow hSsup
    (fun t ht w => (hResidual t ht w).2.1)
  refine ⟨AH,AR,AS,AK,hReadH,hReadR,hReadS,hReadK,hcAH,hcAR,hcAS,hcAK,?_,?_⟩
  · intro t ht
    have hr := action_norm_from_slice μ hSchur hR hPR hReadR ht
      (mul_nonneg hb (pow_nonneg ht.1.le _)) (fun w => hRrate t ht w)
    have hs := action_norm_from_slice μ hSchur hS hPS hReadS ht
      (mul_nonneg hCs (pow_nonneg ht.1.le _)) (fun w => hSrate t ht w)
    refine ⟨(hAH t ht).1, ?_, ?_, (hAH t ht).2.1, (hAH t ht).2.2,
      (hAR t ht).2.1, (hAR t ht).2.2, (hAS t ht).2.1, (hAS t ht).2.2,
      (hAK t ht).2.1, (hAK t ht).2.2⟩
    · convert hr using 1
      ring
    · change ‖AS t‖ ≤ (Cs*vol)*t^m
      convert hs using 1
      ring
  · intro t ht f
    obtain ⟨hiR, hxR⟩ := hConvRS t ht f
    obtain ⟨hiH, hxH⟩ := hConvHS t ht f
    refine ⟨hiR,hiH,?_,?_⟩
    · rw [← hxR]
      exact read_cancel_at μ hReadR hReadS hReadRS ht (fun w => (hResidual t ht w).2.2.1) f
    · rw [← hxH]
      exact read_sum_at μ hReadH hReadHS hReadK ht (fun w => (hResidual t ht w).2.2.2.1) f
end

run_cmd recordBoundary "FOUR_SCHUR_ACTIONS_AND_TWO_EXACT_COMPOSITIONS"

theorem the_same_round_volterra_correction_has_exact_schur_actions_and_operator_resolvent :
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
    letI : BorelSpace S4 := S4RoundVolume.borelSpace;
    let μ := S4RoundVolume.roundVolume;
    letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1;
    let vol := max 1 (μ.real (Set.univ : Set S4));
    let band := Ioc (0 : ℝ) 1;
    let mt := fun t : ℝ => (volume : Measure ℝ).restrict (Ioo (0 : ℝ) t);
    ∀ n m : ℕ,
    let F := EuclideanSpace ℂ (Fin (n+n));
    let M := F →L[ℂ] F;
    let L := Lp F 2 μ;
    let Ker := ℝ → S4 × S4 → M;
    let Op := ℝ → L →L[ℂ] L;
    let joint := fun (K : Ker) =>
      ContinuousOn (fun q : ℝ × (S4 × S4) => K q.1 q.2) {q | q.1 ∈ band};
    let pair := fun (K R : Ker) (t : ℝ) (w : S4 × S4) (p : ℝ × S4) =>
      (K (t-p.1) (w.1,p.2)).comp (R p.1 (p.2,w.2));
    let join := fun (K R : Ker) (t : ℝ) (w : S4 × S4) =>
      ∫ s, ∫ z : S4, pair K R t w (s,z) ∂μ ∂(mt t);
    let conv := fun (A B : Op) (t : ℝ) (f : L) => ∫ s, A (t-s) (B s f) ∂(mt t);
    let projected := fun (P : S4 → M) (K : Ker) =>
      ∀ t ∈ band, ∀ x y : S4, (P x).comp (K t (x,y)) = K t (x,y) ∧
        (K t (x,y)).comp (P y) = K t (x,y);
    let read := fun (K : Ker) (A : Op) =>
      ∀ t ∈ band, ∀ f : L,
      ∃ g : ContinuousMap S4 F,
        (∀ x : S4, Integrable (fun y : S4 => K t (x,y) (f y)) μ ∧
          g x = (∫ y : S4, K t (x,y) (f y) ∂μ)) ∧
        ContinuousMap.toLp 2 μ ℂ g = A t f;
    ∀ (P : S4 → M) (cP : Continuous P) (bP : ∀ x v, ‖P x v‖ ≤ ‖v‖),
    let Q := S4RoundL2Projection.roundL2FieldOperator (n+n) P cP bP;
    ∀ (H R : Ker) (a c b : ℝ), 0 ≤ a → 0 ≤ c → 0 ≤ b →
      joint H → joint R → projected P H → projected P R →
      (∀ t ∈ band, ∀ x : S4, (∫ y : S4, ‖H t (x,y)‖ ∂μ) ≤ a) →
      (∀ t ∈ band, ∀ y : S4, (∫ x : S4, ‖H t (x,y)‖ ∂μ) ≤ c) →
      (∀ t ∈ band, ∀ w : S4 × S4, ‖R t w‖ ≤ b * t ^ m) →
    ∃ W : ℕ → Ker, W 0 = R ∧
      (∀ q : ℕ, joint (W q) ∧ projected P (W q)) ∧
      (∀ (q : ℕ) (t : ℝ), t ∈ band → ∀ w : S4 × S4,
        W (q+1) t w = join R (W q) t w ∧
        ‖W q t w‖ ≤ (b ^ (q+1) * vol ^ q) * t ^ (m+q) / (q.factorial : ℝ)) ∧
    let sign := fun q : ℕ => (-1 : ℝ) ^ (q+1);
    let S := fun (t : ℝ) (w : S4 × S4) => ∑' q : ℕ, sign q • W q t w;
    let K := fun (t : ℝ) (w : S4 × S4) => H t w + ∑' q : ℕ, sign q • join H (W q) t w;
      joint S ∧ joint K ∧ projected P S ∧ projected P K ∧
      (∀ t ∈ band, ∀ w : S4 × S4,
        Integrable (pair R S t w) ((mt t).prod μ) ∧ Integrable (pair H S t w) ((mt t).prod μ) ∧
        R t w + S t w + join R S t w = 0 ∧ K t w = H t w + join H S t w ∧
        ‖S t w‖ ≤ (b * Real.exp (b * vol)) * t ^ m ∧
        ‖K t w - H t w‖ ≤ (a * b * Real.exp (b * vol)) * t ^ (m+1)) ∧
      ∃ (AH AR AS AK : Op), read H AH ∧ read R AR ∧ read S AS ∧ read K AK ∧
        ContinuousOn AH band ∧ ContinuousOn AR band ∧ ContinuousOn AS band ∧ ContinuousOn AK band ∧
        (∀ t ∈ band,
          ‖AH t‖ ≤ Real.sqrt (a*c) ∧ ‖AR t‖ ≤ (b*vol) * t ^ m ∧
          ‖AS t‖ ≤ ((b * Real.exp (b*vol))*vol) * t ^ m ∧
          (AH t).comp Q = AH t ∧ Q.comp (AH t) = AH t ∧
          (AR t).comp Q = AR t ∧ Q.comp (AR t) = AR t ∧
          (AS t).comp Q = AS t ∧ Q.comp (AS t) = AS t ∧
          (AK t).comp Q = AK t ∧ Q.comp (AK t) = AK t) ∧
        ∀ t ∈ band, ∀ f : L,
          Integrable (fun s : ℝ => AR (t-s) (AS s f)) (mt t) ∧
          Integrable (fun s : ℝ => AH (t-s) (AS s f)) (mt t) ∧
          AR t f + AS t f + conv AR AS t f = 0 ∧
          AK t f = AH t f + conv AH AS t f := by
  dsimp only
  intro n m P cP bP H R a c b ha hc hb hH hR hPH hPR hHrow hHcol hRbound
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  let μ := S4RoundVolume.roundVolume
  letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  let F := EuclideanSpace ℂ (Fin (n+n))
  let Q := S4RoundL2Projection.roundL2FieldOperator (n+n) P cP bP
  have hSchur : SchurActions μ P Q :=
    S4SameRoundKernelSchurVolterraAction.round_continuous_kernels_give_exact_schur_actions_on_the_same_projected_l2
      (n+n) P cP bP
  have hV : VolterraComposition (F := F) μ :=
    S4SameRoundKernelSchurVolterraAction.round_space_time_volterra_kernel_composition_is_the_same_l2_action_composition
      (n+n)
  obtain ⟨W,hW0,hWJoint,hWStep,hSJoint,hKJoint,hWP,hSP,hKP,hSRate,_,_,hLast⟩ :=
    S4SameProjectedVolterraResolvent.the_same_round_volterra_resolvent_preserves_both_original_projections_and_residual_order
      n m P H R a b ha hb hH hR
      (fun t ht ht₁ w => hPH t ⟨ht,ht₁⟩ w.1 w.2)
      (fun t ht ht₁ w => hPR t ⟨ht,ht₁⟩ w.1 w.2)
      (fun t ht ht₁ x => hHrow t ⟨ht,ht₁⟩ x)
      (fun t ht ht₁ w => hRbound t ⟨ht,ht₁⟩ w)
  let S : Kernel S4 F := fun t w => ∑' q : ℕ, ((-1 : ℝ) ^ (q+1)) • W q t w
  let K : Kernel S4 F := fun t w =>
    H t w + ∑' q : ℕ, ((-1 : ℝ) ^ (q+1)) • kernelJoin μ H (W q) t w
  have hPS : projectedKernel P S := fun t ht x y => hSP t ht.1 ht.2 (x,y)
  have hPK : projectedKernel P K := fun t ht x y => hKP t ht.1 ht.2 (x,y)
  have hResidual (t : ℝ) (ht : t ∈ band) (w : S4 × S4) :
      Integrable (kernelPair R S t w) ((timeMeasure t).prod μ) ∧
      Integrable (kernelPair H S t w) ((timeMeasure t).prod μ) ∧
      R t w + S t w + kernelJoin μ R S t w = 0 ∧
      K t w = H t w + kernelJoin μ H S t w ∧
      ‖S t w‖ ≤ (b*Real.exp (b*massScale μ))*t^m ∧
      ‖K t w - H t w‖ ≤ (a*b*Real.exp (b*massScale μ))*t^(m+1) := by
    obtain ⟨_,_,hiR,hiH,hZero,hEq,hBound⟩ := hLast t ht.1 ht.2 w
    exact ⟨hiR,hiH,hZero,hEq,hSRate t ht.1 ht.2 w,hBound⟩
  refine ⟨W,hW0,?_,?_,hSJoint,hKJoint,hPS,hPK,hResidual,?_⟩
  · exact fun q => ⟨hWJoint q, fun t ht x y => hWP q t ht.1 ht.2 (x,y)⟩
  · intro q t ht w
    obtain ⟨_,_,hEq,hBd,_⟩ := hWStep q t ht.1 ht.2 w
    exact ⟨hEq,hBd⟩
  · exact assemble_same_actions μ P Q hSchur hV H R S K a c b m ha hc hb
      hH hR hSJoint hKJoint hPH hPR hPS hPK hHrow hHcol hRbound hResidual

run_cmd recordBoundary "ACTUAL_B673_B674_SINGLE_W_S_K_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameActualRoundVolterraOperatorActions
