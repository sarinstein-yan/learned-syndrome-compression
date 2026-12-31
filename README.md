# Fault tolerance under learned syndrome compression

The Lean library proves the mathematical statements under the hypotheses in the proof guide. The Python and C programs compute the quantities in the figures and tables, including witnesses that can be checked without repeating a census. All inputs are external. The code is licensed under MIT. The original providers' terms apply to their software, data and weights.

## Proofs

With Lean managed by elan, run the following from the repository root.

```sh
cd lean
lake exe cache get
./verify.sh --fresh
```

The verifier builds the library, checks the dependencies of the public theorems and replays proofs in the kernel. [The theorem index](lean/Predecoder.lean) exposes all statements with their original hypotheses. See [the proof guide](lean/README.md) for the correspondence.

## Numerical setup

Use Python with standard library support for `hashlib.file_digest`, a Linux C compiler and Make. Run the commands below from the repository root.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
make
python src/run.py timing -d 5 --shots 32
```

The timing example needs no downloads beyond the dependencies. For network experiments, place the following inputs under `inputs/`, or set `QEC_INPUTS` to the parent directory containing the same subdirectories.

| Directory | Contents |
|---|---|
| `qadapt/v2/` | [QAdapt](https://huggingface.co/Qhub-AI/QAdapt/tree/63e54b21c6d88fd13c18789059017801244b86f2/v2) including the inference patch, weight manifest and baselines |
| `ising/` | [Ising-Decoding](https://github.com/NVIDIA/Ising-Decoding/tree/33acb152e403bc189f2effdb07f1a87b34c745f1) with the QAdapt inference patch applied. All model families use this evaluator and circuit generator. |
| `quantispect/` | [QuantiSpect](https://huggingface.co/quantispect/QuantiSpect-V1/tree/d57fabfc652872c1b47aa8bc905a6f9bb20ec145) with its code, configuration and weights |
| `nvidia/Fast/` | [Ising-Fast 1.0.77](https://huggingface.co/nvidia/Ising-Decoder-SurfaceCode-1-Fast/tree/77b3a3f444612afe838fa0ece526b4c588541576), the weights released by NVIDIA |
| `nvidia/Accurate/` | [Ising-Accurate 1.0.86](https://huggingface.co/nvidia/Ising-Decoder-SurfaceCode-1-Accurate/tree/6ee63c01b24b08a475721c40809d33e445050647), the weights released by NVIDIA |
| `willow/google_105Q_surface_code_d3_d5_d7/` | Extract the [Willow surface-code archive](https://doi.org/10.5281/zenodo.13273331) preserving the patch, basis and round directories. Keep the ideal and SI1000 circuits, metadata, detectors, actual flips and Libra predictions. |

After obtaining QAdapt and the Willow archive, prepare the common evaluator once.

```sh
git clone https://github.com/NVIDIA/Ising-Decoding.git inputs/ising
git -C inputs/ising checkout 33acb152e403bc189f2effdb07f1a87b34c745f1
git -C inputs/ising apply ../qadapt/v2/qadapt-v2-inference.patch
python src/run.py example --willow -d 3 -b Z --model QAdapt
```

The example injects two physical histories into the noiseless circuit. Both must produce an empty residual and frame one, with opposite logical outcomes. Use `example` for the other entries in [the witness list](src/witnesses.py). Each index selects an alternative in the flattened circuit, in instruction, target and Pauli order.

The two NVIDIA repositories open after a Hugging Face account accepts the NVIDIA Open Model License on both model pages. Log in with `hf auth login` from the `huggingface_hub` package and download the pinned revisions. The loader checks the SHA-256 digest of every weight file.

```sh
hf download nvidia/Ising-Decoder-SurfaceCode-1-Fast --revision 77b3a3f444612afe838fa0ece526b4c588541576 --local-dir inputs/nvidia/Fast
hf download nvidia/Ising-Decoder-SurfaceCode-1-Accurate --revision 6ee63c01b24b08a475721c40809d33e445050647 --local-dir inputs/nvidia/Accurate
python src/run.py example -d 5 -b Z --model Ising-Fast
```

## Reproducing the numerical results

`python src/run.py --help` lists the twelve model names. Commands return JSON and accept `-o FILE`. The default basis is Z. Repeat basis-specific commands with `-b X`. The names Ising-Fast and Ising-Accurate denote the weights released by NVIDIA. Fast-T0 denotes `Ising-Fast-T0-best` from the QAdapt release, a separately trained network with the architecture of Ising-Fast. The patched Ising software supplies the shared evaluation code.

Use `--device cuda` to run the networks on CUDA. The NVIDIA weights are released in half precision. They run in half precision on CUDA, as in the paper, and in single precision on the CPU. A change in floating-point arithmetic can affect individual decisions near a threshold.

Full enumeration, noise curves and gap scans can be expensive. The examples above and the following two commands give short checks.

```sh
python src/run.py records -d 7 -T 10 --shots 8 --batch 4
python src/run.py volume -d 5 -T 10 --p .003 --shots 32
```

### Exponents and open ends

- Run `census -d 5 --model QAdapt` after `python src/run.py`. Repeat at distances 3, 5 and 7, for both bases and every model, with and without `--willow`. The census includes the blank record and all singles. Native distance 5 also uses all distinct-channel pairs, as does native distance 7 for Ising-Fast and Ising-Accurate. The Willow pair bounds use direct injection. For native distance 7 intersect the resulting intervals with the upper bounds from `search` below. For the `replay` pipeline the census also injects one two-fault history per basis outside the string family.
- `rf` groups by residual and frame and predicts the original flip. `r` groups by residual and predicts the flip XOR frame. An order is exact when its lower and upper limits coincide. `coefficient` multiplies the common channel multiplier raised to this order. `margin` reports the contribution of single faults before and after suppressing the last two output layers at Willow distance 5. The first-order coefficient `leading_mass` uses the common multiplier as its variable. The exact probability of a failure with exactly one fault at multiplier one is `nominal_single_probability`. It includes the probability that all other locations remain silent.
- `failures -d 5 --model Ising-Fast` decodes all pairs of distinct single-fault records with the network pipeline and with matching of the complete record. It returns the number of failing pairs and the number weighted by repeated entries of the error model. Repeat for Ising-Accurate and both bases.
- `visibility -d 5` traces one event at a time with all corrections suppressed. Counts are in canonical half-layer order. The final measured layer is invisible to the network and retained in the residual.
- `records -d 7 -T 10 --model QAdapt` pools all patches and both bases. Use distances 3, 5 and 7, durations 10, 30 and 50, and QAdapt, Ising-Fast, Ising-Accurate and Fast-T0. The default is 50,000 archived shots per condition. Error rates use pooled counts. The added-flip estimate uses paired changes. The plotted normal interval propagates uncertainty in the paired difference with the observed denominator held fixed. At distance 3 and ten rounds the minority counts retain patch and basis identity. Per-condition bounds use Clopper–Pearson with tail probabilities 0.025 and 0.05/162. The pooled estimates use independent-shot KL bounds with tail probability 0.05/3, which covers the complete messages of any two networks together with Libra.

### Gap response and larger distances

```sh
python src/run.py fit --model QAdapt -o fit.json
python src/run.py search --model QAdapt --fit fit.json -d 13 -b Z
python src/run.py toggles --model QAdapt
python src/run.py pairs --model Fast-T0 -d 21
python src/run.py forced --model Ising-Fast -d 19
python src/run.py forced --model Ising-Accurate -d 27
```

Fit each model separately. The grid averages within each feasible distance, basis, time class (early, middle or late), variant, gap and run length, then gives each cell equal weight. The five-gap-width grid has 127,710 placements. Restricting the width to three gives 83,590. Both scores are returned. The zero-budget entry forwards all events. For the distance-13 panel sum the middle-time boundary counts over both bases.

The search uses gaps of at most three edges. Only distance-13 filling frequencies enter the ranking. Search all twelve networks at odd distances 7 through 13. Continue QAdapt, Ising-Fast, Fast-T0 and QuantiSpect through 21, and Ising-Accurate through 23. The distance-7 X case of htnet-t0-best includes all seven times. The search returns verified upper bounds. The forced test uses the first loss distance predicted by the architecture, 19 for Ising-Fast and Fast-T0 and 27 for Ising-Accurate. The toggle test for Ising-Fast, Ising-Accurate, QAdapt and QuantiSpect uses 128 contexts per basis at distance 21. `distant` is the share of trials in which a correction 13 to 19 steps from the switched event changes, with an interval from resampling entire contexts within basis. `joint` counts the pairs of events that share a responding correction at each separation, and `reach` is the largest such separation. Pair-response counts and joint counts start at separation one.

### Cluster rule and noise

The cluster rule with m = ℓ = t is implemented in [certificates.py](src/certificates.py) and [certify.c](src/certify.c). The code and the Lean files call an explanation of a cluster with at most that many faults a certificate, and the code calls the buffer of the paper `margin`.

- `curve -b Z --model QAdapt` computes the Willow distance-5 curve over all noise levels. Repeat for Fast-T0 and both bases. The exact low orders, conditional draws through weight 27, projected matching control at weight three, upper tail and uncertainty are in [noise.py](src/noise.py). Only Fast-T0's released and margin branches sample weight two. For every signature through weight two the C implementation of the rule must clear the relevant detectors and return the true logical flip. Use `resolved` to select plotted points.
- `high --p .005 --model QAdapt` runs the native distance-5 comparison with 200,000 shots. Repeat at .01 for both bases and both models. The low-weight share uses an exact sum over up to two faults even if the direct sample is small.
- `volume -T 40 --p .003` compares the cluster rule with the two-fault table. Use both bases, 5, 10, 20 and 40 rounds, and .001 and .003 with 16,384 shots per case. Pool the `settled` counts, which are the records resolved without a network, across bases.
- `timing -d 9 --p .003` measures the C solver on 131,072 projected rotated-memory records. Use distances 5, 7, 9 and 13 and .001 and .003. The timer includes per-record scratch allocation and excludes construction of the distance table.

The nominal noise parameter scales channel odds. For a channel with reference alternative weights summing to q, the event probability at multiplier λ is λq/(1+λq). The nominal two-qubit scales are .001 for Willow and .010005 for QAdapt. The released pipeline keeps its original matching prior. The other simulated branches rebuild the prior at each multiplier. Use the same small integer `--seed` for paired model comparisons and different seeds across independently pooled settings.


## Figures

`python src/plot.py --commands` prints the numerical commands for all six figures without starting them. Supply figure numbers to restrict the list. Run the printed commands from the repository root in order, then use `python src/plot.py` with the same figure numbers. For example, Figure 1 requires just the two injected histories.

```sh
python src/plot.py --commands 1
mkdir -p results
python src/run.py example --willow -d 3 -b Z --model QAdapt -o results/example_--willow_-d_3_-b_Z_--model_QAdapt.json
python src/plot.py 1
```

The plotting code reads JSON results, verifies the schematic examples and writes PDFs under `results/`. [artwork.py](src/artwork.py) draws text, curves and plane geometry with Matplotlib as vector graphics at the printed size, and it renders the three-dimensional lattices with PyVista. Without a display on Linux it renders through EGL. Every figure is checked for overlapping or clipped text when it is saved. Text is set in Arial if it is installed and otherwise in Liberation Sans, and `FONT_DIR` can name a folder with these fonts.

New plots use the computed points directly. Panel 6d plots the measured 99th percentile for the current run. Panels 6e and 6f use the total logical error probability of each condition. Sampling and local timing can change the plotted values.
