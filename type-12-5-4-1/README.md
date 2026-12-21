# Five teams of twelve and one of four

**Yes, 168 meetings of five suffice.** Everyone meets each person outside their team exactly once. Teammates never meet. This is an index-one group divisible design with block size five and type $12^5 4^1$.

[Read the construction and proof](CONSTRUCTION.md) · [Download the 168 meetings](blocks_12_5_4_1.txt)

Each line of the list gives the five people in one meeting. The teams are 0–11, 12–23, 24–35, 36–47, 48–59 and 60–63. The first line, `0 12 33 39 56`, takes one person from each large team. In 108 meetings the small team is absent. In the remaining 60 meetings one member of the small team joins four people from four different large teams. The list places no meetings into rounds.

There are $10\cdot12^2+5\cdot12\cdot4=1680$ pairs from different teams. Each meeting accounts for ten of them, so any solution has exactly 168 meetings.

## Reproduce the result

Run these commands from this directory with Python 3.10 or newer. Both scripts use only the standard library.

```sh
python replay.py
python check318.py
```

* [replay.py](replay.py) reads the fourteen starting rows in the proof, checks both tables, and regenerates the meeting list. Use `python replay.py --emit` to print it.
* [check318.py](check318.py) independently reconstructs the design and compares it with the text and Lean lists. It checks all 2,016 pairs, each person's meeting count, and the four partitions of the 60 people on large teams. It also tests 19 deliberately faulty inputs and checks Forbes's separate 68-person example.

For the formal proof, use Lean 4.9.0 as specified in [lean-toolchain](lean-toolchain). No additional libraries are required.

```sh
lean Design12_5_4_1.lean
```

[The Lean file](Design12_5_4_1.lean) proves the group sizes and existence from the explicit list. The translation argument and literature references are outside the formal proof.

## Scope and credit

This construction supplies the case $(g,m)=(12,4)$ listed as a possible exception in [Forbes (2023), Theorem 3.2, p. 9](https://ajc.maths.uq.edu.au/pdf/87/ajc_v87_p001.pdf#page=9). The claim is limited to existence for these parameters. No priority or uniqueness claim is made.

Christopher Nelson · Multitude Observatory - Multipass AI LLC · [ORCID 0009-0008-1359-2574](https://orcid.org/0009-0008-1359-2574) · support@multipassai.com

Multitude used Gemini to find the design and write the Lean proof. GPT independently checked the design and wrote the compact construction and replay script. A separate Gemini session wrote the independent verifier and checked the compact construction. Christopher Nelson approved publication. These automated checks do not constitute human peer review.
