"""Spike: check that pysats + SATS 0.8.1 run, print GSVM bidders, goods and interests.

Usage (separate Python 3.12 venv with pysats): python gsvm_probe.py <folder containing sats-0.8.1.jar>
"""
import os, sys
os.environ["PYJNIUS_CLASSPATH"] = sys.argv[1]
from pysats import PySats
m = PySats.getInstance().create_gsvm(seed=1)
print("bidders", list(m.get_bidder_ids()), "goods", list(m.get_good_ids()))
for b in m.get_bidder_ids():
    print(b, "interest", list(m.get_goods_of_interest(b)))
v = [0]*len(m.get_good_ids()); v[0]=1
print("value b0 good0", m.calculate_value(0, v))
